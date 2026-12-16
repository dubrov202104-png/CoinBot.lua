--[[
    CoinBot AI v6.6 — Snowflake Coins (Fish an Anime RNG) для Xeno
    AI v6.6: проверка стен на нескольких высотах, честное обучение обходу и корректный учёт маршрутов.
]]

local env = getgenv()
if env.CoinBotCleanup then pcall(env.CoinBotCleanup) end

local Players = game:GetService("Players")
local UserInputService = game:GetService("UserInputService")
local CollectionService = game:GetService("CollectionService")

local player = Players.LocalPlayer
local camera = workspace.CurrentCamera

-- ================= НАСТРОЙКИ =================
local SEARCH_RADIUS = 600
local CELL_SIZE = 4
local MAX_ASTAR_NODES = 420
local WINDOW_RADIUS = 9
local WAYPOINT_REACH_DIST = 3.0
local STUCK_COOLDOWN = 12
local LOOP_DELAY = 0.05
local REPATH_COOLDOWN = 2.8
local JUMP_COOLDOWN = 0.65

local MAX_STEP_UP = 5.5
local NORMAL_STEP = 2.0
local MAX_DROP = 12.0

local COIN_MAX_DIM = 11.0
local COIN_MIN_THICKNESS = 1.0
local COIN_MAX_PLATE_SPAN = 6.0

local HITBOX_PADDING = Vector3.new(2.2, 2.2, 2.2)
local TARGET_PADDING = Vector3.new(3.2, 3.2, 3.2)
local RED_COLOR = Color3.fromRGB(255, 65, 65)
local GREEN_COLOR = Color3.fromRGB(0, 255, 130)
local MAX_PATH_PARTS = 28

-- Постоянное обучение (Xeno/executor должен поддерживать readfile/writefile).
local AI_MEMORY_FILE = "CoinBotAI_v6_memory.json"
local AI_SAVE_INTERVAL = 20
local AI_MAX_CELLS = 700
local AI_FAILURE_WEIGHT = 5.0
local AI_SUCCESS_REWARD = 1.4
local AI_STATIONARY_LIMIT = 3.0       -- через 3 секунды неподвижности запускаем восстановление маршрута
local AI_ROUTE_NO_PROGRESS_LIMIT = 30.0 -- пересмотр маршрута после 30 секунд без прогресса
local AI_ROUTE_HISTORY_LIMIT = 180
local AI_REPEAT_ROUTE_PENALTY = 3.0

local COIN_KEYWORDS = {
    "snowflakecoin", "snowflake coin", "snowflake_coin",
    "wintercoin", "winter coin", "coin", "snowflake", "flake", "token"
}

local BAD_KEYWORDS = {
    "board", "leader", "sign", "gui", "frame", "rank", "table", "billboard",
    "text", "label", "panel", "screen", "wall", "shop", "store", "button",
    "pad", "zone", "trigger", "spawn", "npc", "display", "stats", "top", "title"
}

-- ================= СОСТОЯНИЕ =================
local isRunning = false
local hitboxEnabled = false
local pathEnabled = false
local aiLearningEnabled = true
local hitboxSizeValue = 50
local hitboxPaddingScale = 1.0
local legitHitboxEnabled = false
local tpHitboxEnabled = false
local tpEnabled = false
local tpAutoFarm = false
local tpInterval = 0.45
local tpHitboxSizeValue = 50
local tpHitboxPaddingScale = 1.0
local tpLastTeleport = 0
local tpCoinCooldowns = {}
local destroyed = false

local initializedWatchers = false
local hasScannedOnce = false
local lastScanTime = 0

local coinCache = {}
local stuckCoins = {}
local connections = {}

local coinAdornments = {}
local pathFolder = nil
local pathPool = nil

local currentTarget = nil
local currentWaypoints = {}
local waypointIndex = 1
local lastRepathTime = 0
local forceRepath = false
local lastMovePos = Vector3.zero
local lastMoveCheckTime = 0
local lastJumpTime = 0
local stuckCounter = 0

-- Штрафы за длительную неподвижность и повтор одного и того же маршрута.
local stationarySeconds = 0
local stationaryPenaltyApplied = false
local penaltyPoints = 0
local activeRouteSignature = nil
local activeRouteCells = {}
local activeRouteStartDistance = math.huge
local activeRouteBestDistance = math.huge
local lastRouteProgressTime = 0
local activeCoinRouteKey = nil
local aiGetCoinRouteKey -- defined after getCoinPosition()
local aiResetCoinFailures -- defined after getCoinPosition()
local aiFinishActiveRoute -- forward declaration: used by target/coin handlers below

-- Анти-отталкивание
local pushbackTimer = 0
local baseWalkSpeed = nil
local speedBoostUntil = 0
local lastMoveToPos = nil
local lastMoveToTime = 0

-- Выход с движущихся лент: временный боковой манёвр при устойчивом сносе.
local conveyorEscapeUntil = 0
local conveyorEscapeCooldown = 0
local conveyorEscapeDirection = nil
local conveyorEscapeGoal = nil

-- Локальный обход стен с обучением предпочтительной стороны.
local obstacleDetourGoal = nil
local obstacleDetourUntil = 0
local obstacleDetourKey = nil
local obstacleDetourSide = nil
local obstacleDetourStart = nil
local obstacleDetourStartTargetDistance = math.huge

-- Фильтр рейкастов и кэш пола
local filterDirty = true
local rayParams = RaycastParams.new()
rayParams.FilterType = Enum.RaycastFilterType.Exclude
rayParams.IgnoreWater = true
rayParams.FilterDescendantsInstances = {}

local floorCache = {} -- [cellKey] = { pos = Vector3/nil, time = tick() }

-- ================= ПОСТОЯННАЯ ПАМЯТЬ AI =================
local HttpService = game:GetService("HttpService")
local aiMemory = {version = 3, cells = {}, routes = {}, coinFailures = {}, coinReassess = {}, obstacles = {}, stats = {success = 0, failures = 0, saves = 0, penaltyPoints = 0, repeatedRoutes = 0, idlePenalties = 0, coinRoutePenalties = 0, obstacleDetours = 0, obstacleLessons = 0}}
local aiLastSave = 0
local aiStorageAvailable = type(readfile) == "function" and type(writefile) == "function"
local aiStatus = aiStorageAvailable and "память подключена" or "только сессия (нет readfile/writefile)"

local function aiCellKey(pos)
    local gx = math.floor(pos.X / CELL_SIZE)
    local gz = math.floor(pos.Z / CELL_SIZE)
    return tostring(gx) .. "_" .. tostring(gz)
end

local function aiGetCell(pos)
    return aiMemory.cells[aiCellKey(pos)]
end

local function aiRecord(pos, success)
    if not aiLearningEnabled or not pos then return end
    local key = aiCellKey(pos)
    local rec = aiMemory.cells[key] or {fail = 0, win = 0, seen = 0}
    rec.seen = (rec.seen or 0) + 1
    if success then
        rec.win = math.min((rec.win or 0) + 1, 50)
        rec.fail = math.max((rec.fail or 0) - 1, 0)
        aiMemory.stats.success = (aiMemory.stats.success or 0) + 1
    else
        rec.fail = math.min((rec.fail or 0) + 1, 30)
        aiMemory.stats.failures = (aiMemory.stats.failures or 0) + 1
    end
    rec.updated = os.time()
    aiMemory.cells[key] = rec

    local count = 0
    for _ in pairs(aiMemory.cells) do count += 1 end
    if count > AI_MAX_CELLS then
        local oldestKey, oldestTime = nil, math.huge
        for k, v in pairs(aiMemory.cells) do
            local t = tonumber(v.updated) or 0
            if t < oldestTime then oldestTime, oldestKey = t, k end
        end
        if oldestKey then aiMemory.cells[oldestKey] = nil end
    end
end

local function aiCellPenalty(pos)
    local rec = aiGetCell(pos)
    if not rec then return 0 end
    local fail = tonumber(rec.fail) or 0
    local win = tonumber(rec.win) or 0
    return math.max(0, math.min(32, fail * AI_FAILURE_WEIGHT - win * AI_SUCCESS_REWARD))
end

local function aiBuildRouteSignature(waypoints, targetPos)
    local parts = {"T", aiCellKey(targetPos)}
    local cells = {}
    for i = 1, math.min(#waypoints, 8) do
        local pos = waypoints[i] and waypoints[i].pos
        if pos then
            local key = aiCellKey(pos)
            if cells[#cells] ~= key then
                table.insert(cells, key)
                table.insert(parts, key)
            end
        end
    end
    return table.concat(parts, "|"), cells
end

local function aiRegisterRoute(waypoints, targetPos, startDistance, targetCoin)
    if not aiLearningEnabled then return end
    local signature, cells = aiBuildRouteSignature(waypoints, targetPos)
    local newCoinRouteKey = aiGetCoinRouteKey and aiGetCoinRouteKey(targetCoin) or nil

    -- Не перезаписываем активный маршрут молча: иначе его попытка теряется.
    -- Если подпись совпадает, продолжаем ту же попытку без искусственного штрафа.
    if activeRouteSignature and activeRouteSignature ~= signature then
        aiFinishActiveRoute(false)
    end
    if activeRouteSignature == signature then
        activeCoinRouteKey = newCoinRouteKey
        if startDistance < activeRouteBestDistance - 1.0 then
            activeRouteBestDistance = startDistance
            lastRouteProgressTime = tick()
        end
        return
    end

    activeCoinRouteKey = newCoinRouteKey
    local routes = aiMemory.routes or {}
    aiMemory.routes = routes
    local rec = routes[signature]
    if not rec then
        rec = {attempts = 0, failures = 0, successes = 0, bestDistance = startDistance, updated = os.time()}
        routes[signature] = rec
    else
        -- Повторяемая трасса, у которой нет подтверждённого успеха, получает штраф.
        if (tonumber(rec.failures) or 0) > (tonumber(rec.successes) or 0) then
            rec.failures = (tonumber(rec.failures) or 0) + 1
            penaltyPoints += 1
            aiMemory.stats.penaltyPoints = (aiMemory.stats.penaltyPoints or 0) + 1
            aiMemory.stats.repeatedRoutes = (aiMemory.stats.repeatedRoutes or 0) + 1
            for i = 1, #cells do
                local posKey = cells[i]
                local cell = aiMemory.cells[posKey] or {fail = 0, win = 0, seen = 0}
                cell.fail = math.min((tonumber(cell.fail) or 0) + AI_REPEAT_ROUTE_PENALTY, 30)
                cell.seen = (tonumber(cell.seen) or 0) + 1
                cell.updated = os.time()
                aiMemory.cells[posKey] = cell
            end
        end
        rec.bestDistance = math.min(tonumber(rec.bestDistance) or startDistance, startDistance)
    end
    rec.attempts = (tonumber(rec.attempts) or 0) + 1
    rec.updated = os.time()

    local routeCount = 0
    for _ in pairs(routes) do routeCount += 1 end
    if routeCount > AI_ROUTE_HISTORY_LIMIT then
        local oldestKey, oldestTime = nil, math.huge
        for k, v in pairs(routes) do
            local t = tonumber(v.updated) or 0
            if t < oldestTime then oldestTime, oldestKey = t, k end
        end
        if oldestKey then routes[oldestKey] = nil end
    end

    activeRouteSignature = signature
    activeRouteCells = cells
    activeRouteStartDistance = startDistance
    activeRouteBestDistance = startDistance
    lastRouteProgressTime = tick()
end

aiFinishActiveRoute = function(success)
    if not aiLearningEnabled then
        activeCoinRouteKey = nil
        activeRouteSignature = nil
        activeRouteCells = {}
        activeRouteStartDistance = math.huge
        activeRouteBestDistance = math.huge
        return
    end
    if not activeRouteSignature then return end
    local rec = aiMemory.routes and aiMemory.routes[activeRouteSignature]
    if rec then
        if success then
            rec.successes = (tonumber(rec.successes) or 0) + 1
            rec.bestDistance = 0
        else
            rec.failures = (tonumber(rec.failures) or 0) + 1
        end
        rec.updated = os.time()
    end

    -- Счётчик ведётся отдельно для каждой монеты. После 5 провалов
    -- каждый следующий неудачный маршрут добавляет одно штрафное очко.
    if activeCoinRouteKey then
        aiMemory.coinFailures = aiMemory.coinFailures or {}
        if success then
            aiMemory.coinFailures[activeCoinRouteKey] = nil
        else
            local failures = (tonumber(aiMemory.coinFailures[activeCoinRouteKey]) or 0) + 1
            aiMemory.coinFailures[activeCoinRouteKey] = failures
            if failures > 5 then
                penaltyPoints += 1
                aiMemory.stats.penaltyPoints = (aiMemory.stats.penaltyPoints or 0) + 1
                aiMemory.stats.coinRoutePenalties = (aiMemory.stats.coinRoutePenalties or 0) + 1

                -- После шестой неудачи фиксируем необходимость переоценки маршрута
                -- именно к этой монете. Следующий расчёт начнётся с текущей позиции.
                aiMemory.coinReassess = aiMemory.coinReassess or {}
                local reassess = aiMemory.coinReassess[activeCoinRouteKey] or {attempts = 0}
                reassess.attempts = (tonumber(reassess.attempts) or 0) + 1
                reassess.lastFailure = os.time()
                reassess.lastKnownPosition = aiCellKey(lastMovePos)
                aiMemory.coinReassess[activeCoinRouteKey] = reassess
                forceRepath = true
                currentWaypoints = {}
                waypointIndex = 1
                lastMoveToPos = nil
                lastMoveToTime = 0
            end
        end
    end

    activeCoinRouteKey = nil
    activeRouteSignature = nil
    activeRouteCells = {}
    activeRouteStartDistance = math.huge
    activeRouteBestDistance = math.huge
end

local function aiLoadMemory()
    if not aiStorageAvailable then return end
    local ok, raw = pcall(readfile, AI_MEMORY_FILE)
    if not ok or type(raw) ~= "string" or raw == "" then return end
    local decodedOk, decoded = pcall(function() return HttpService:JSONDecode(raw) end)
    if decodedOk and type(decoded) == "table" and type(decoded.cells) == "table" then
        aiMemory = decoded
        aiMemory.stats = aiMemory.stats or {success = 0, failures = 0, saves = 0}
        aiMemory.stats.penaltyPoints = aiMemory.stats.penaltyPoints or 0
        aiMemory.stats.repeatedRoutes = aiMemory.stats.repeatedRoutes or 0
        aiMemory.stats.idlePenalties = aiMemory.stats.idlePenalties or 0
        aiMemory.stats.coinRoutePenalties = aiMemory.stats.coinRoutePenalties or 0
        aiMemory.routes = aiMemory.routes or {}
        aiMemory.coinFailures = aiMemory.coinFailures or {}
        aiMemory.coinReassess = aiMemory.coinReassess or {}
        aiMemory.obstacles = aiMemory.obstacles or {}
        aiMemory.stats.obstacleDetours = aiMemory.stats.obstacleDetours or 0
        aiMemory.stats.obstacleLessons = aiMemory.stats.obstacleLessons or 0
        aiStatus = "постоянная память загружена"
    end
end

local function aiSaveMemory(force)
    if not aiLearningEnabled or not aiStorageAvailable then return false end
    local now = tick()
    if not force and now - aiLastSave < AI_SAVE_INTERVAL then return false end
    local okEncode, encoded = pcall(function() return HttpService:JSONEncode(aiMemory) end)
    if not okEncode then aiStatus = "ошибка кодирования памяти"; return false end
    local okWrite = pcall(writefile, AI_MEMORY_FILE, encoded)
    if okWrite then
        aiLastSave = now
        aiMemory.stats.saves = (aiMemory.stats.saves or 0) + 1
        aiStatus = "память сохранена"
        return true
    end
    aiStatus = "ошибка сохранения памяти"
    return false
end

aiLoadMemory()

local function markFilterDirty()
    filterDirty = true
end

local function applyRayFilterIfNeeded()
    if not filterDirty then return end
    filterDirty = false
    local list = {}
    if player.Character then table.insert(list, player.Character) end
    if pathFolder then table.insert(list, pathFolder) end
    for coin in pairs(coinCache) do
        if coin and coin.Parent then
            table.insert(list, coin)
        end
    end
    rayParams.FilterDescendantsInstances = list
end

-- ================= УТИЛИТЫ =================
local function getCharacterParts()
    local char = player.Character
    if not char then return nil, nil end
    return char:FindFirstChildOfClass("Humanoid"), char:FindFirstChild("HumanoidRootPart")
end

local function hasBadKeyword(nameStr)
    if not nameStr then return false end
    local lower = nameStr:lower()
    for _, bad in ipairs(BAD_KEYWORDS) do
        if lower:find(bad, 1, true) then return true end
    end
    return false
end

-- Быстрая проверка без GetDescendants()
local function isBoardOrGuiFast(obj)
    if not obj then return false end
    if obj:IsA("GuiObject") or obj:IsA("SurfaceGui") or obj:IsA("BillboardGui") or obj:IsA("TextLabel") or obj:IsA("TextButton") or obj:IsA("TextMesh") then
        return true
    end

    local check = obj
    for _ = 1, 4 do
        if not check or check == workspace then break end
        if hasBadKeyword(check.Name) then return true end
        check = check.Parent
    end

    -- Проверка прямых детей на GUI/текст (быстро, без рекурсии)
    local textCount = 0
    local guiCount = 0
    for _, child in ipairs(obj:GetChildren()) do
        if child:IsA("TextLabel") or child:IsA("TextButton") or child:IsA("TextMesh") or child:IsA("TextBox") then
            textCount += 1
        elseif child:IsA("SurfaceGui") or child:IsA("BillboardGui") or child:IsA("ScreenGui") then
            guiCount += 1
        end
        if textCount >= 2 or guiCount >= 1 then
            return true
        end
    end

    return false
end

local function getObjectSize(obj)
    if obj:IsA("BasePart") then
        return obj.Size
    elseif obj:IsA("Model") then
        local ok, size = pcall(function() return obj:GetExtentsSize() end)
        if ok and size then return size end
    end
    return nil
end

local function isReasonableCoinSize(obj)
    local size = getObjectSize(obj)
    if not size then return false end

    local maxDim = math.max(size.X, size.Y, size.Z)
    local minDim = math.min(size.X, size.Y, size.Z)

    if maxDim > COIN_MAX_DIM then return false end
    if minDim < COIN_MIN_THICKNESS and maxDim > COIN_MAX_PLATE_SPAN then return false end

    if size.X * size.Y > 70 or size.X * size.Z > 70 or size.Y * size.Z > 70 then
        return false
    end

    return true
end

local function isCoinObject(obj)
    if not obj or not obj.Parent then return false end
    if not (obj:IsA("BasePart") or obj:IsA("Model")) then return false end
    if obj:IsA("Terrain") then return false end
    if player.Character and obj:IsDescendantOf(player.Character) then return false end
    if obj == pathFolder then return false end
    if isBoardOrGuiFast(obj) then return false end

    local nameLower = obj.Name:lower()
    local matched = false
    for _, kw in ipairs(COIN_KEYWORDS) do
        if nameLower:find(kw, 1, true) then
            matched = true
            break
        end
    end
    if not matched then
        for _, tag in ipairs({"Coin", "SnowflakeCoin", "EventCoin", "Pickup"}) do
            if CollectionService:HasTag(obj, tag) then
                matched = true
                break
            end
        end
    end
    if not matched then return false end
    if not isReasonableCoinSize(obj) then return false end

    if obj:IsA("Model") then
        local foundPart = false
        for _, d in ipairs(obj:GetChildren()) do
            if d:IsA("BasePart") and not isBoardOrGuiFast(d) then
                local s = d.Size
                if math.max(s.X, s.Y, s.Z) <= COIN_MAX_DIM then
                    foundPart = true
                    break
                end
            end
        end
        if not foundPart then return false end
    end

    return true
end

local function getCoinPart(coin)
    if not coin or not coin.Parent then return nil end
    if coin:IsA("BasePart") then return coin end
    if coin:IsA("Model") then
        if coin.PrimaryPart and not isBoardOrGuiFast(coin.PrimaryPart) then
            return coin.PrimaryPart
        end
        local best = nil
        local bestSize = 0
        for _, d in ipairs(coin:GetChildren()) do
            if d:IsA("BasePart") and not isBoardOrGuiFast(d) then
                local maxD = math.max(d.Size.X, d.Size.Y, d.Size.Z)
                if maxD <= COIN_MAX_DIM and d.Size.Magnitude > bestSize then
                    bestSize = d.Size.Magnitude
                    best = d
                end
            end
        end
        return best
    end
    return nil
end

local function getCoinPosition(coin)
    local part = getCoinPart(coin)
    if not part then return nil end
    if coin:IsA("Model") then
        local ok, pivot = pcall(function() return coin:GetPivot().Position end)
        if ok and pivot then return pivot end
    end
    return part.Position
end

-- Уникальный ключ монеты для независимого счёта неудачных маршрутов.
-- Включаем путь объекта и его координатную ячейку, чтобы одноимённые монеты
-- в разных местах не делили общий счётчик.
aiGetCoinRouteKey = function(coin)
    if not coin then return nil end
    local pos = getCoinPosition(coin)
    if not pos then return nil end
    local ok, fullName = pcall(function() return coin:GetFullName() end)
    if not ok or type(fullName) ~= "string" then
        fullName = tostring(coin.Name)
    end
    return fullName .. "@" .. aiCellKey(pos)
end

aiResetCoinFailures = function(coin)
    local key = aiGetCoinRouteKey and aiGetCoinRouteKey(coin)
    if key and aiMemory.coinFailures then
        aiMemory.coinFailures[key] = nil
    end
end

-- ================= ХИТБОКС =================
local function destroyCoinAdornment(coin)
    local rec = coinAdornments[coin]
    if rec then
        if rec.adornment and rec.adornment.Parent then
            pcall(function() rec.adornment:Destroy() end)
        end
        coinAdornments[coin] = nil
    end
end

local function refreshCoinAdornment(coin)
    if not (hitboxEnabled or tpHitboxEnabled) or destroyed or not coin or not coin.Parent or not isCoinObject(coin) then
        destroyCoinAdornment(coin)
        return
    end

    local part = getCoinPart(coin)
    if not part then return end

    local isTarget = (coin == currentTarget)
    local rec = coinAdornments[coin]

    if not rec or not rec.adornment or not rec.adornment.Parent or rec.part ~= part then
        destroyCoinAdornment(coin)
        local adorn = Instance.new("BoxHandleAdornment")
        adorn.Name = "CoinHitboxVisual"
        adorn.AlwaysOnTop = true
        adorn.Adornee = part
        adorn.CFrame = CFrame.new()
        adorn.Parent = camera
        rec = {part = part, adornment = adorn}
        coinAdornments[coin] = rec
    end

    local adorn = rec.adornment
    local baseSize = part.Size
    if coin:IsA("Model") then
        local ok, ext = pcall(function() return coin:GetExtentsSize() end)
        if ok and ext then baseSize = ext end
    end

    adorn.Size = baseSize + (isTarget and TARGET_PADDING or HITBOX_PADDING) * (tpHitboxEnabled and tpHitboxPaddingScale or hitboxPaddingScale)
    adorn.Color3 = isTarget and GREEN_COLOR or RED_COLOR
    adorn.Transparency = isTarget and 0.25 or 0.45
    adorn.ZIndex = isTarget and 5 or 2
end

local function clearAllAdornments()
    for coin in pairs(coinAdornments) do
        destroyCoinAdornment(coin)
    end
end

local function setTargetCoin(newTarget)
    local old = currentTarget
    currentTarget = newTarget
    if old and old ~= newTarget then
        refreshCoinAdornment(old)
    end
    if newTarget then
        refreshCoinAdornment(newTarget)
    end
    if old ~= newTarget then
        if activeRouteSignature then
            aiFinishActiveRoute(false)
        end
        forceRepath = true
        currentWaypoints = {}
        waypointIndex = 1
        stuckCounter = 0
    end
end

-- ================= ПОИСК МОНЕТ =================
local function removeCoin(obj)
    if coinCache[obj] then
        if currentTarget == obj then
            local collectedPos = getCoinPosition(obj)
            if collectedPos then aiRecord(collectedPos, true) end
            local collectedKey = aiGetCoinRouteKey and aiGetCoinRouteKey(obj)
            aiResetCoinFailures(obj)
            if collectedKey and aiMemory.coinReassess then
                aiMemory.coinReassess[collectedKey] = nil
            end
            aiFinishActiveRoute(true)
            stationarySeconds = 0
            stationaryPenaltyApplied = false
            aiSaveMemory(true)
        end
        coinCache[obj] = nil
        stuckCoins[obj] = nil
        destroyCoinAdornment(obj)
        markFilterDirty()
        if currentTarget == obj then
            setTargetCoin(nil)
        end
    else
        destroyCoinAdornment(obj)
    end
end

local function addCoin(obj)
    if coinCache[obj] then
        if not isCoinObject(obj) then removeCoin(obj) end
        return
    end
    if isCoinObject(obj) then
        coinCache[obj] = true
        markFilterDirty()
        if hitboxEnabled then
            refreshCoinAdornment(obj)
        end
    end
end

local function watchContainer(container)
    if not container then return end
    if container:GetAttribute("CoinBotWatched") then return end
    container:SetAttribute("CoinBotWatched", true)
    table.insert(connections, container.ChildAdded:Connect(function(child)
        task.defer(function()
            if destroyed then return end
            addCoin(child)
        end)
    end))
    table.insert(connections, container.ChildRemoved:Connect(removeCoin))
end

local function cleanCoinCache()
    local toRemove = {}
    for coin in pairs(coinCache) do
        if not coin or not coin.Parent or not isCoinObject(coin) then
            table.insert(toRemove, coin)
        end
    end
    for _, coin in ipairs(toRemove) do
        removeCoin(coin)
    end
end

local function scanSafe()
    cleanCoinCache()
    local visited = 0
    local maxVisited = 1500
    local maxDepth = 2

    local function scanFolder(folder, depth)
        if not folder or depth > maxDepth then return end
        watchContainer(folder)
        for _, child in ipairs(folder:GetChildren()) do
            visited += 1
            if visited > maxVisited then return end
            if child == player.Character or child == camera or child:IsA("Terrain") then continue end
            if isBoardOrGuiFast(child) then continue end

            if isCoinObject(child) then
                addCoin(child)
            elseif (child:IsA("Folder") or child:IsA("Model")) and depth < maxDepth then
                if child:IsA("Folder") or #child:GetChildren() <= 60 then
                    scanFolder(child, depth + 1)
                end
            end
        end
    end

    watchContainer(workspace)
    for _, child in ipairs(workspace:GetChildren()) do
        visited += 1
        if visited > maxVisited then break end
        if child == player.Character or child == camera or child:IsA("Terrain") then continue end
        if isBoardOrGuiFast(child) then continue end

        if isCoinObject(child) then
            addCoin(child)
        elseif child:IsA("Folder") or child:IsA("Model") then
            scanFolder(child, 1)
        end
    end

    hasScannedOnce = true
    lastScanTime = tick()
    markFilterDirty()
end

local function setupCollectionWatchers()
    if initializedWatchers then return end
    initializedWatchers = true
    for _, tag in ipairs({"Coin", "SnowflakeCoin", "EventCoin", "Pickup"}) do
        for _, obj in ipairs(CollectionService:GetTagged(tag)) do
            addCoin(obj)
        end
        table.insert(connections, CollectionService:GetInstanceAddedSignal(tag):Connect(addCoin))
        table.insert(connections, CollectionService:GetInstanceRemovedSignal(tag):Connect(removeCoin))
    end
end

local function ensureInitialized()
    if not initializedWatchers then setupCollectionWatchers() end
    if not hasScannedOnce or (tick() - lastScanTime) > 4.0 then
        scanSafe()
    end
end

local function getCoinScore(myPos, targetPos)
    local diff = targetPos - myPos
    local distXZ = Vector3.new(diff.X, 0, diff.Z).Magnitude
    local dy = diff.Y
    local score = distXZ + math.abs(dy) * 1.5

    -- Монеты высоко над игроком не должны выигрывать выбор только из-за близости по X/Z.
    if dy > MAX_STEP_UP then
        score += (dy - MAX_STEP_UP) * 32.0
    elseif dy > NORMAL_STEP then
        score += (dy - NORMAL_STEP) * 7.0
    end
    -- Монеты в местах частых неудач временно становятся менее привлекательными.
    score += aiCellPenalty(targetPos) * 2.0
    return score
end

local function getSortedCoins()
    local hum, hrp = getCharacterParts()
    if not hrp then return {} end
    local myPos = hrp.Position
    local now = tick()
    local list = {}

    for coin in pairs(coinCache) do
        if coin and coin.Parent and isCoinObject(coin) then
            local skipUntil = stuckCoins[coin]
            if not skipUntil or now >= skipUntil then
                local pos = getCoinPosition(coin)
                if pos then
                    local dist = (myPos - pos).Magnitude
                    if dist <= SEARCH_RADIUS then
                        local score = getCoinScore(myPos, pos)
                        table.insert(list, {coin = coin, dist = dist, score = score, pos = pos})
                    end
                end
            end
        end
    end

    table.sort(list, function(a, b) return a.score < b.score end)
    return list
end

-- ================= ЛИНИЯ ПУТИ =================
local function ensurePathPool()
    if pathFolder and pathFolder.Parent then return end
    pathFolder = Instance.new("Folder")
    pathFolder.Name = "CoinBotPathVisual"
    pathFolder.Parent = workspace

    pathPool = {}
    for i = 1, MAX_PATH_PARTS do
        local seg = Instance.new("Part")
        seg.Name = "PathSeg_" .. i
        seg.Anchored = true
        seg.CanCollide = false
        seg.CanQuery = false
        seg.CanTouch = false
        seg.Massless = true
        seg.Material = Enum.Material.Neon
        seg.Color = GREEN_COLOR
        seg.Transparency = 1
        seg.Size = Vector3.new(0.2, 0.2, 0.2)
        seg.Parent = pathFolder
        table.insert(pathPool, seg)
    end
    markFilterDirty()
end

local function clearPathVisual()
    if pathPool then
        for _, seg in ipairs(pathPool) do
            if seg and seg.Parent then
                seg.Transparency = 1
            end
        end
    end
end

local function drawPathVisual(startPos, waypoints)
    if not pathEnabled then return end
    ensurePathPool()
    if not pathFolder then return end

    for _, seg in ipairs(pathPool) do seg.Transparency = 1 end
    local points = {startPos}
    for _, wp in ipairs(waypoints) do table.insert(points, wp.pos) end

    local idx = 1
    for i = 2, #points do
        if idx > MAX_PATH_PARTS then break end
        local p1 = points[i - 1]
        local p2 = points[i]
        local dist = (p2 - p1).Magnitude
        if dist > 0.25 then
            local seg = pathPool[idx]
            seg.Size = Vector3.new(0.22, 0.22, dist)
            seg.CFrame = CFrame.lookAt((p1 + p2) * 0.5, p2)
            seg.Transparency = 0.2
            idx += 1
        end
    end
end

-- ================= A* С КЭШЕМ ПОЛА =================
local function getFloorInCell(wx, wz, refY)
    local qx = math.floor(wx / CELL_SIZE)
    local qz = math.floor(wz / CELL_SIZE)
    local qy = math.floor(refY / 4)
    local cacheKey = qx .. "_" .. qz .. "_" .. qy
    local now = tick()

    local cached = floorCache[cacheKey]
    if cached and (now - cached.time) < 1.2 then
        return cached.pos
    end

    applyRayFilterIfNeeded()
    local origin = Vector3.new(wx, refY + 7.0, wz)
    local hit = workspace:Raycast(origin, Vector3.new(0, -14, 0), rayParams)

    local resultPos = nil
    if hit and hit.Normal.Y >= 0.55 then
        local floorPos = hit.Position
        if floorPos.Y - refY <= MAX_STEP_UP + 0.5 and floorPos.Y - refY >= -(MAX_DROP + 2) then
            local headHit = workspace:Raycast(floorPos + Vector3.new(0, 2.0, 0), Vector3.new(0, 3.4, 0), rayParams)
            if not headHit then
                resultPos = floorPos
            end
        end
    end

    floorCache[cacheKey] = { pos = resultPos, time = now }
    return resultPos
end

local function getObstacleTopY(instance)
    if not instance then return nil end
    local ok, topY = pcall(function()
        if instance:IsA("BasePart") then
            return instance.Position.Y + instance.Size.Y * 0.5
        elseif instance:IsA("Model") then
            local cf, size = instance:GetBoundingBox()
            return cf.Position.Y + size.Y * 0.5
        end
        local part = instance:FindFirstAncestorWhichIsA("BasePart")
        if part then return part.Position.Y + part.Size.Y * 0.5 end
        local model = instance:FindFirstAncestorWhichIsA("Model")
        if model then
            local cf, size = model:GetBoundingBox()
            return cf.Position.Y + size.Y * 0.5
        end
        return nil
    end)
    return ok and topY or nil
end

local function canJumpOverObstacle(fromPos, toPos, direction, obstacleHit)
    -- Не прыгаем через высокие стены: оцениваем реальную верхнюю грань объекта.
    local topY = getObstacleTopY(obstacleHit and obstacleHit.Instance)
    if not topY then return false end

    local obstacleHeight = topY - fromPos.Y
    local MAX_JUMP_OBSTACLE_HEIGHT = 3.0
    local MIN_JUMP_OBSTACLE_HEIGHT = 0.35
    if obstacleHeight < MIN_JUMP_OBSTACLE_HEIGHT or obstacleHeight > MAX_JUMP_OBSTACLE_HEIGHT then
        return false
    end

    -- Проверяем, что над препятствием есть место для прыжка, а после него — место для приземления.
    local side = Vector3.new(-direction.Z, 0, direction.X) * 0.75
    local offsets = {Vector3.zero, side, -side}
    local elevatedCenterY = fromPos.Y + obstacleHeight + 2.0
    local elevatedSize = Vector3.new(1.8, 1.8, 1.8)
    local elevatedStart = CFrame.new(fromPos.X, elevatedCenterY, fromPos.Z)
    local elevatedHit = workspace:Blockcast(elevatedStart, elevatedSize, Vector3.new(toPos.X - fromPos.X, 0, toPos.Z - fromPos.Z), rayParams)
    if elevatedHit then return false end

    -- Полный объём персонажа должен быть свободен на точке приземления.
    local landingCenter = toPos + Vector3.new(0, 2.0, 0)
    local landingHit = workspace:Blockcast(
        CFrame.new(landingCenter), Vector3.new(1.8, 3.8, 1.8), Vector3.new(0, 0.15, 0), rayParams
    )
    if landingHit then return false end

    -- Дополнительная проверка потолка над траекторией прыжка.
    for _, off in ipairs(offsets) do
        local ceilingOrigin = fromPos + off + Vector3.new(0, obstacleHeight + 3.0, 0)
        if workspace:Raycast(ceilingOrigin, Vector3.new(toPos.X - fromPos.X, 0, toPos.Z - fromPos.Z), rayParams) then
            return false
        end
    end

    return true
end

local function checkStep(fromPos, toPos)
    local diff = toPos - fromPos
    local dy = diff.Y
    if dy > MAX_STEP_UP or dy < -MAX_DROP then return nil end

    local flat = Vector3.new(diff.X, 0, diff.Z)
    local distXZ = flat.Magnitude
    if distXZ < 0.2 then
        return (dy > NORMAL_STEP) and "jump" or "walk"
    end

    applyRayFilterIfNeeded()
    local dir = flat.Unit
    local side = Vector3.new(-dir.Z, 0, dir.X) * 1.0
    local offsets = {Vector3.zero, side, -side}
    local heights = {0.65, 1.45, 2.25, 3.05}

    if dy > NORMAL_STEP then
        local landingCenter = toPos + Vector3.new(0, 2.0, 0)
        local landingHead = workspace:Blockcast(
            CFrame.new(landingCenter), Vector3.new(1.8, 3.8, 1.8), Vector3.new(0, 2.4, 0), rayParams
        )
        if landingHead then return nil end
        return "jump"
    end

    local castStart = CFrame.new(fromPos + Vector3.new(0, 2.0, 0))
    local castSize = Vector3.new(2.0, 3.8, 2.0)
    local bodyHit = workspace:Blockcast(castStart, castSize, diff, rayParams)

    if bodyHit then
        if canJumpOverObstacle(fromPos, toPos, dir, bodyHit) then
            return "jump"
        end
        return nil
    end

    for _, off in ipairs(offsets) do
        for _, h in ipairs(heights) do
            local a = fromPos + off + Vector3.new(0, h, 0)
            local b = toPos + off + Vector3.new(0, h, 0)
            local hit = workspace:Raycast(a, b - a, rayParams)
            if hit then
                if canJumpOverObstacle(fromPos, toPos, dir, hit) then
                    return "jump"
                end
                return nil
            end
        end
    end

    return "walk"
end

local function findPathAStar(startPos, targetPos)
    -- HRP.Position is usually above the floor, while A* nodes are floor positions.
    -- Normalize the first node so the first collision sweep is not performed too high.
    local startFloor = getFloorInCell(startPos.X, startPos.Z, startPos.Y + 3.0)
    if startFloor then
        startPos = Vector3.new(startPos.X, startFloor.Y, startPos.Z)
    end

    local diffDirect = targetPos - startPos
    local distXZDirect = Vector3.new(diffDirect.X, 0, diffDirect.Z).Magnitude
    if distXZDirect < 5.0 then
        local targetFloor = getFloorInCell(targetPos.X, targetPos.Z, startPos.Y + MAX_STEP_UP) or targetPos
        local st = checkStep(startPos, targetFloor)
        if st then
            return { { pos = targetPos, jump = (st == "jump" or diffDirect.Y > NORMAL_STEP) } }, true
        end
    end

    local startGX = math.floor(startPos.X / CELL_SIZE)
    local startGZ = math.floor(startPos.Z / CELL_SIZE)
    local goalGX = math.floor(targetPos.X / CELL_SIZE)
    local goalGZ = math.floor(targetPos.Z / CELL_SIZE)

    local dxCells = goalGX - startGX
    local dzCells = goalGZ - startGZ
    local distCells = math.max(math.abs(dxCells), math.abs(dzCells))

    local stepX, stepZ = 0, 0
    if distCells > WINDOW_RADIUS then
        local len = math.max(math.abs(dxCells), math.abs(dzCells), 1)
        stepX = math.floor(dxCells / len * WINDOW_RADIUS)
        stepZ = math.floor(dzCells / len * WINDOW_RADIUS)
    else
        stepX = dxCells
        stepZ = dzCells
    end

    local minGX = math.min(startGX, startGX + stepX) - 3
    local maxGX = math.max(startGX, startGX + stepX) + 3
    local minGZ = math.min(startGZ, startGZ + stepZ) - 3
    local maxGZ = math.max(startGZ, startGZ + stepZ) + 3

    local nodeCache = {}
    local function getNodePos(gx, gz, refY)
        local key = gx .. "_" .. gz
        if nodeCache[key] ~= nil then return nodeCache[key] end
        local wx = gx * CELL_SIZE + CELL_SIZE * 0.5
        local wz = gz * CELL_SIZE + CELL_SIZE * 0.5
        local pos = getFloorInCell(wx, wz, refY)
        nodeCache[key] = pos or false
        return nodeCache[key]
    end

    local startKey = startGX .. "_" .. startGZ
    local goalKey = goalGX .. "_" .. goalGZ
    local goalFloor = getNodePos(goalGX, goalGZ, targetPos.Y) or targetPos

    local open = {
        [startKey] = {
            gx = startGX, gz = startGZ, g = 0, pos = startPos,
            f = math.abs(goalGX - startGX) + math.abs(goalGZ - startGZ),
            parent = nil
        }
    }
    local openList = { startKey }
    local closed = {}
    local bestNodeKey = startKey
    local bestScore = math.huge
    local iterations = 0

    local dirs = {
        {1, 0, 1}, {-1, 0, 1}, {0, 1, 1}, {0, -1, 1},
        {1, 1, 1.414}, {1, -1, 1.414}, {-1, 1, 1.414}, {-1, -1, 1.414}
    }

    while #openList > 0 and iterations < MAX_ASTAR_NODES do
        iterations += 1
        local bestIdx = 1
        for i = 2, #openList do
            if open[openList[i]].f < open[openList[bestIdx]].f then bestIdx = i end
        end
        local currentKey = table.remove(openList, bestIdx)
        local current = open[currentKey]
        if current and not closed[currentKey] then
            closed[currentKey] = true

            local hToGoal = (Vector3.new(current.pos.X, 0, current.pos.Z) - Vector3.new(targetPos.X, 0, targetPos.Z)).Magnitude
            local score = current.g + hToGoal + math.abs(goalFloor.Y - current.pos.Y) * 1.2
            if score < bestScore then
                bestScore = score
                bestNodeKey = currentKey
            end

            if currentKey == goalKey then
                bestNodeKey = goalKey
                break
            end

            for _, d in ipairs(dirs) do
                local nx = current.gx + d[1]
                local nz = current.gz + d[2]
                if nx >= minGX and nx <= maxGX and nz >= minGZ and nz <= maxGZ then
                    local nKey = nx .. "_" .. nz
                    if not closed[nKey] then
                        local nPos = getNodePos(nx, nz, current.pos.Y)
                        if nPos then
                            local valid = true
                            if d[3] > 1 then
                                local pX = getNodePos(current.gx + d[1], current.gz, current.pos.Y)
                                local pZ = getNodePos(current.gx, current.gz + d[2], current.pos.Y)
                                if not pX or not pZ or not checkStep(current.pos, pX) or not checkStep(current.pos, pZ) then
                                    valid = false
                                end
                            end
                            if valid then
                                local stepType = checkStep(current.pos, nPos)
                                if stepType then
                                    local stepCost = d[3] + math.max(0, nPos.Y - current.pos.Y) * 0.8
                                    if stepType == "jump" then stepCost += 3.0 end
                                    -- Обученная стоимость клетки: избегаем повторных тупиков,
                                    -- но не блокируем их навсегда (штраф ограничен).
                                    stepCost += aiCellPenalty(nPos)

                                    local ng = current.g + stepCost
                                    local node = open[nKey]
                                    if not node or ng < node.g then
                                        local heuristic = math.abs(goalGX - nx) + math.abs(goalGZ - nz)
                                        open[nKey] = {
                                            gx = nx, gz = nz, g = ng,
                                            f = ng + heuristic, parent = currentKey,
                                            pos = nPos, jumpFromParent = (stepType == "jump")
                                        }
                                        table.insert(openList, nKey)
                                    end
                                end
                            end
                        end
                    end
                end
            end
        end
    end

    local waypoints = {}
    local key = bestNodeKey
    local guard = 0
    while key and guard < 90 do
        guard += 1
        local node = open[key]
        if not node then break end
        table.insert(waypoints, 1, { pos = node.pos, jump = node.jumpFromParent or false })
        key = node.parent
    end

    local reachedGoal = (bestNodeKey == goalKey)
    if reachedGoal then
        -- Не заставляем Humanoid идти в воздух/сквозь стену к pivot монеты.
        -- Сначала приходим на поверхность под монетой; финальный подход разрешён
        -- только если сама монета находится в пределах нормального шага.
        local coinAboveFloor = targetPos.Y - goalFloor.Y
        if coinAboveFloor <= MAX_STEP_UP and coinAboveFloor >= -MAX_DROP then
            table.insert(waypoints, { pos = targetPos, jump = (coinAboveFloor > NORMAL_STEP) })
        else
            table.insert(waypoints, { pos = goalFloor, jump = false })
        end
    end
    return waypoints, reachedGoal
end

-- ================= ДВИЖЕНИЕ И АНТИ-ОТТАЛКИВАНИЕ =================
local function resetMovement()
    currentWaypoints = {}
    waypointIndex = 1
    stuckCounter = 0
    stationarySeconds = 0
    stationaryPenaltyApplied = false
    forceRepath = true
    lastMoveCheckTime = 0
    pushbackTimer = 0
    conveyorEscapeUntil = 0
    conveyorEscapeDirection = nil
    conveyorEscapeGoal = nil
    local hum = getCharacterParts()
    if hum then
        pcall(function() hum:Move(Vector3.zero, false) end)
        if baseWalkSpeed then
            pcall(function() hum.WalkSpeed = baseWalkSpeed end)
        end
    end
end

local function stopHumanoid()
    local hum, hrp = getCharacterParts()
    if hum then
        pcall(function()
            if hrp then hum:MoveTo(hrp.Position) end
            hum:Move(Vector3.zero, false)
            if baseWalkSpeed then hum.WalkSpeed = baseWalkSpeed end
        end)
    end
    lastMoveToPos = nil
    lastMoveToTime = 0
end

-- MoveTo запускается только при смене точки или периодическом обновлении.
-- В отличие от Move из фонового task-цикла, команда не должна перезаписываться
-- стандартным контроллером игрока каждый кадр.
local function issueMoveTo(hum, destination, now)
    if not lastMoveToPos
        or (destination - lastMoveToPos).Magnitude >= 1.0
        or (now - lastMoveToTime) >= 1.5 then
        hum:MoveTo(destination)
        lastMoveToPos = destination
        lastMoveToTime = now
    end
end

local function chooseConveyorEscapeDirection(hrp, dirToTarget)
    applyRayFilterIfNeeded()
    local flat = Vector3.new(dirToTarget.X, 0, dirToTarget.Z)
    if flat.Magnitude < 0.1 then
        flat = Vector3.new(hrp.CFrame.LookVector.X, 0, hrp.CFrame.LookVector.Z)
    end
    if flat.Magnitude < 0.1 then return nil end

    flat = flat.Unit
    local side = Vector3.new(-flat.Z, 0, flat.X)
    local origin = hrp.Position + Vector3.new(0, 2.2, 0)
    local leftHit = workspace:Raycast(origin, side * 12, rayParams)
    local rightHit = workspace:Raycast(origin, -side * 12, rayParams)
    local leftClear = leftHit and (leftHit.Position - origin).Magnitude or 12
    local rightClear = rightHit and (rightHit.Position - origin).Magnitude or 12

    if leftClear < 2 and rightClear < 2 then return nil end
    return (leftClear >= rightClear) and side or -side
end

-- Выбирает свободную сторону стены и учитывает прошлые успешные обходы.
local function chooseObstacleDetour(hrp, dirToTarget)
    applyRayFilterIfNeeded()
    local flat = Vector3.new(dirToTarget.X, 0, dirToTarget.Z)
    if flat.Magnitude < 0.1 then return nil end
    flat = flat.Unit
    local side = Vector3.new(-flat.Z, 0, flat.X)
    local origin = hrp.Position + Vector3.new(0, 2.2, 0)
    local forwardHit = workspace:Raycast(origin, flat * 7, rayParams)
    if not forwardHit then return nil end

    local leftHit = workspace:Raycast(origin, side * 9, rayParams)
    local rightHit = workspace:Raycast(origin, -side * 9, rayParams)
    local leftClear = leftHit and (leftHit.Position - origin).Magnitude or 9
    local rightClear = rightHit and (rightHit.Position - origin).Magnitude or 9
    local key = aiCellKey(forwardHit.Position)
    aiMemory.obstacles = aiMemory.obstacles or {}
    local lesson = aiMemory.obstacles[key] or {left = 0, right = 0, leftFail = 0, rightFail = 0}

    local leftScore = leftClear + (tonumber(lesson.left) or 0) * 2 - (tonumber(lesson.leftFail) or 0) * 3
    local rightScore = rightClear + (tonumber(lesson.right) or 0) * 2 - (tonumber(lesson.rightFail) or 0) * 3
    if leftClear < 2.5 and rightClear < 2.5 then return nil end
    local chosen = (leftScore >= rightScore and leftClear >= 2.5) and side or -side
    local chosenName = chosen == side and "left" or "right"

    local lateral = (chosenName == "left") and leftClear or rightClear
    local sideDistance = math.min(7, math.max(3.5, lateral - 1.5))
    local goal = hrp.Position + chosen * sideDistance + flat * 3.5
    local floorHit = workspace:Raycast(goal + Vector3.new(0, 7, 0), Vector3.new(0, -18, 0), rayParams)
    if not floorHit then
        goal = hrp.Position + chosen * math.min(4, sideDistance)
        floorHit = workspace:Raycast(goal + Vector3.new(0, 7, 0), Vector3.new(0, -18, 0), rayParams)
    end
    if not floorHit then return nil end
    goal = Vector3.new(goal.X, floorHit.Position.Y + 2.5, goal.Z)
    return goal, key, chosenName
end

local function finishObstacleDetour(success)
    if not obstacleDetourKey or not obstacleDetourSide then return end

    -- Достижение боковой точки само по себе не означает обход стены.
    -- Засчитываем успех только если персонаж реально сместился и стал
    -- заметно ближе к текущей монете относительно начала манёвра.
    if success then
        local character = player.Character
        local root = character and character:FindFirstChild("HumanoidRootPart")
        local coinPos = currentTarget and getCoinPosition(currentTarget) or nil
        if not root or not obstacleDetourStart or not coinPos then
            success = false
        else
            local moved = (root.Position - obstacleDetourStart).Magnitude
            local currentDistance = (coinPos - root.Position).Magnitude
            local madeProgress = obstacleDetourStartTargetDistance - currentDistance
            if moved < 2.0 or madeProgress < 2.0 then
                success = false
            end
        end
    end

    aiMemory.obstacles = aiMemory.obstacles or {}
    local lesson = aiMemory.obstacles[obstacleDetourKey] or {left = 0, right = 0, leftFail = 0, rightFail = 0}
    local field = success and obstacleDetourSide or (obstacleDetourSide .. "Fail")
    lesson[field] = math.min((tonumber(lesson[field]) or 0) + 1, 25)
    lesson.updated = os.time()
    aiMemory.obstacles[obstacleDetourKey] = lesson
    aiMemory.stats.obstacleLessons = (aiMemory.stats.obstacleLessons or 0) + 1
    aiSaveMemory(false)
    obstacleDetourGoal = nil
    obstacleDetourUntil = 0
    obstacleDetourKey = nil
    obstacleDetourSide = nil
    obstacleDetourStart = nil
    obstacleDetourStartTargetDistance = math.huge
    forceRepath = true
    currentWaypoints = {}
    waypointIndex = 1
    lastMoveToPos = nil
    lastMoveToTime = 0
end

-- Определяем синюю поверхность дорожки по цвету детали под персонажем.
-- Это эвристика для показанной на скриншоте синей ленты; обычный синий пол
-- тоже может совпасть, поэтому после обнаружения бот проверяет боковые площадки.
local function isBlueConveyorPart(part)
    if not part or not part:IsA("BasePart") then return false end
    local h, sat, value = part.Color:ToHSV()
    return h >= 0.50 and h <= 0.69 and sat >= 0.28 and value >= 0.22 and value <= 0.90
end

local function findSideExitFromConveyor(hrp, dirToTarget)
    applyRayFilterIfNeeded()
    local flat = Vector3.new(dirToTarget.X, 0, dirToTarget.Z)
    if flat.Magnitude < 0.1 then
        flat = Vector3.new(hrp.CFrame.LookVector.X, 0, hrp.CFrame.LookVector.Z)
    end
    if flat.Magnitude < 0.1 then return nil end
    flat = flat.Unit
    local side = Vector3.new(-flat.Z, 0, flat.X)
    local origin = hrp.Position + Vector3.new(0, 7, 0)

    local candidates = {side, -side}
    for _, direction in ipairs(candidates) do
        -- Ищем обычную поверхность сбоку, а не просто свободное пространство.
        for _, distance in ipairs({7, 10, 13}) do
            local probe = origin + direction * distance
            local hit = workspace:Raycast(probe, Vector3.new(0, -18, 0), rayParams)
            if hit and hit.Normal.Y >= 0.55 and not isBlueConveyorPart(hit.Instance) then
                local head = workspace:Raycast(hit.Position + Vector3.new(0, 2, 0), Vector3.new(0, 3, 0), rayParams)
                if not head then
                    return direction, hit.Position
                end
            end
        end
    end
    return nil
end

local function processMovement()
    local hum, hrp = getCharacterParts()
    if not hum or not hrp or hum.Health <= 0 then return end

    if not baseWalkSpeed then
        baseWalkSpeed = hum.WalkSpeed > 0 and hum.WalkSpeed or 16
    end
    hum.AutoRotate = true
    if hum.Sit then pcall(function() hum.Sit = false end) end
    if hrp.Anchored then pcall(function() hrp.Anchored = false end) end

    local now = tick()

    if currentTarget and (not currentTarget.Parent or not isCoinObject(currentTarget)) then
        setTargetCoin(nil)
    end

    if not currentTarget then
        local sorted = getSortedCoins()
        if #sorted == 0 then
            setTargetCoin(nil)
            hum:Move(Vector3.zero, false)
            clearPathVisual()
            return
        end
        setTargetCoin(sorted[1].coin)
    end

    local targetPos = getCoinPosition(currentTarget)
    if not targetPos then
        setTargetCoin(nil)
        return
    end

    local targetCoinKey = aiGetCoinRouteKey and aiGetCoinRouteKey(currentTarget)
    local targetRouteFailures = targetCoinKey and tonumber(aiMemory.coinFailures[targetCoinKey]) or 0
    local hasReassessedCoin = targetCoinKey and aiMemory.coinReassess and aiMemory.coinReassess[targetCoinKey] ~= nil
    if hasReassessedCoin and targetRouteFailures > 5 then
        aiStatus = "повторная оценка маршрута к монете"
    end

    local diffTarget = targetPos - hrp.Position
    local dist3DTarget = diffTarget.Magnitude

    -- Если текущий маршрут 30 секунд не приближает к этой монете,
    -- завершаем его как неудачный и строим новый от текущей позиции,
    -- не отказываясь от самой монеты.
    if activeRouteSignature and (now - lastRouteProgressTime) >= AI_ROUTE_NO_PROGRESS_LIMIT then
        local failedWp = currentWaypoints[waypointIndex]
        aiRecord(failedWp and failedWp.pos or hrp.Position, false)
        aiRecord(hrp.Position, false)
        aiFinishActiveRoute(false)
        currentWaypoints = {}
        waypointIndex = 1
        stuckCounter = 0
        stationarySeconds = 0
        stationaryPenaltyApplied = false
        forceRepath = true
        lastMoveToPos = nil
        lastMoveToTime = 0
        lastRepathTime = 0
        lastRouteProgressTime = now
        aiSaveMemory(true)
        aiStatus = "30 секунд без прогресса — перестраиваю маршрут"
    end

    -- Проактивный сход с синей дорожки: не ждём, пока лента начнёт сносить игрока.
    if now >= conveyorEscapeCooldown and targetRouteFailures <= 5 then
        applyRayFilterIfNeeded()
        local floorHit = workspace:Raycast(hrp.Position + Vector3.new(0, 4, 0), Vector3.new(0, -10, 0), rayParams)
        if floorHit and isBlueConveyorPart(floorHit.Instance) then
            local escapeDir, sideFloor = findSideExitFromConveyor(hrp, diffTarget)
            if escapeDir and sideFloor then
                conveyorEscapeDirection = escapeDir
                conveyorEscapeGoal = Vector3.new(
                    sideFloor.X + escapeDir.X * 2,
                    sideFloor.Y + 2.5,
                    sideFloor.Z + escapeDir.Z * 2
                )
                conveyorEscapeUntil = now + 1.8
                conveyorEscapeCooldown = now + 4.0
                pushbackTimer = 0
                lastMoveToPos = nil
                lastMoveToTime = 0
                forceRepath = true
            end
        end
    end

    -- Определяем, отталкивает ли нас конвейер/поток назад
    if lastMoveCheckTime == 0 then
        lastMovePos = hrp.Position
        lastMoveCheckTime = now
    else
        local dt = now - lastMoveCheckTime
        if dt >= 0.25 then
            local movedVec = hrp.Position - lastMovePos
            local moved = movedVec.Magnitude
            local flatToTarget = Vector3.new(diffTarget.X, 0, diffTarget.Z)
            local isPushedBack = false

            if flatToTarget.Magnitude > 4 and dist3DTarget > 5 then
                local dirToTarget = flatToTarget.Unit
                local movedFlat = Vector3.new(movedVec.X, 0, movedVec.Z)
                local along = movedFlat:Dot(dirToTarget)
                -- Если сносит назад при попытке идти вперёд
                if along < -0.25 and movedFlat.Magnitude > 0.25 then
                    isPushedBack = true
                end
            end

            if moved < 0.25 and isRunning and #currentWaypoints > 0 then
                stationarySeconds += dt
                if stationarySeconds >= AI_STATIONARY_LIMIT and not stationaryPenaltyApplied then
                    -- Не начисляем внутренний idle-штраф: фиксируем тупик и пробуем
                    -- локальный обход. Если он не поможет, сработает общий таймер 30 секунд.
                    stationaryPenaltyApplied = true
                    local failedWp = currentWaypoints[waypointIndex]
                    aiRecord(failedWp and failedWp.pos or hrp.Position, false)
                    aiRecord(hrp.Position, false)
                    local detourGoal, wallKey, wallSide = chooseObstacleDetour(hrp, flatToTarget)
                    if detourGoal then
                        obstacleDetourGoal = detourGoal
                        obstacleDetourUntil = now + 4.0
                        obstacleDetourKey = wallKey
                        obstacleDetourSide = wallSide
                        obstacleDetourStart = hrp.Position
                        obstacleDetourStartTargetDistance = (targetPos - hrp.Position).Magnitude
                        aiMemory.stats.obstacleDetours = (aiMemory.stats.obstacleDetours or 0) + 1
                    else
                        aiFinishActiveRoute(false)
                        currentWaypoints = {}
                        waypointIndex = 1
                        forceRepath = true
                    end
                    lastMoveToPos = nil
                    lastMoveToTime = 0
                    stationarySeconds = 0
                    aiSaveMemory(true)
                end
            elseif moved >= 0.25 then
                stationarySeconds = 0
                stationaryPenaltyApplied = false
            end

            if isPushedBack then
                pushbackTimer += dt
                speedBoostUntil = now + 0.6
                stuckCounter = 0 -- это не тупик, не штрафуем монету

                -- Если лента устойчиво сносит назад, делаем боковой выход,
                -- вместо бесконечной попытки идти против её направления.
                if pushbackTimer >= 0.75 and now >= conveyorEscapeCooldown then
                    if targetRouteFailures <= 5 then
                        local escapeDir = chooseConveyorEscapeDirection(hrp, flatToTarget)
                        if escapeDir then
                            conveyorEscapeDirection = escapeDir
                            conveyorEscapeGoal = hrp.Position + escapeDir * 12
                            conveyorEscapeUntil = now + 1.35
                            conveyorEscapeCooldown = now + 3.0
                            pushbackTimer = 0
                            lastMoveToPos = nil
                            lastMoveToTime = 0
                        end
                    else
                        -- После 5 провалов не уходим с нужной дорожки:
                        -- усиливаем движение к монете и пробуем преодолеть снос.
                        speedBoostUntil = now + 1.2
                        if hum.FloorMaterial ~= Enum.Material.Air and (now - lastJumpTime) >= JUMP_COOLDOWN then
                            lastJumpTime = now
                            hum.Jump = true
                        end
                        pushbackTimer = 0
                        lastMoveToPos = nil
                        lastMoveToTime = 0
                        forceRepath = true
                    end
                end
            else
                -- Ручное вмешательство / большой отброс
                if moved > 18 then
                    forceRepath = true
                    stuckCounter = 0
                elseif moved < 0.35 and isRunning and #currentWaypoints > 0 then
                    stuckCounter += 1
                    if stuckCounter == 1 then
                        if hum.FloorMaterial ~= Enum.Material.Air and (now - lastJumpTime) >= JUMP_COOLDOWN then
                            lastJumpTime = now
                            hum.Jump = true
                        end
                    elseif stuckCounter == 6 then
                        -- Сохраняем неудачный участок: будущий A* будет предпочитать обход.
                        local failedWp = currentWaypoints[waypointIndex]
                        aiRecord(failedWp and failedWp.pos or hrp.Position, false)
                        local detourGoal, wallKey, wallSide = chooseObstacleDetour(hrp, flatToTarget)
                        if detourGoal then
                            obstacleDetourGoal = detourGoal
                            obstacleDetourUntil = now + 3.8
                            obstacleDetourKey = wallKey
                            obstacleDetourSide = wallSide
                            obstacleDetourStart = hrp.Position
                            obstacleDetourStartTargetDistance = (targetPos - hrp.Position).Magnitude
                            aiMemory.stats.obstacleDetours = (aiMemory.stats.obstacleDetours or 0) + 1
                            lastMoveToPos = nil
                            lastMoveToTime = 0
                        else
                            aiSaveMemory(false)
                            if (now - lastRepathTime) >= REPATH_COOLDOWN then
                                forceRepath = true
                            end
                        end
                    elseif stuckCounter >= 18 then
                        -- Длительная неудача обучает и клетку цели, и текущую позицию.
                        aiRecord(targetPos, false)
                        aiRecord(hrp.Position, false)
                        aiFinishActiveRoute(false)
                        aiSaveMemory(true)
                        -- Только после длительной неподвижности считаем цель недоступной.
                        if currentTarget then
                            stuckCoins[currentTarget] = now + STUCK_COOLDOWN
                        end
                        setTargetCoin(nil)
                        resetMovement()
                        clearPathVisual()
                        return
                    end
                else
                    stuckCounter = 0
                end
            end

            lastMoveCheckTime = now
            lastMovePos = hrp.Position
        end
    end

    -- Во время обхода стены временно ведём персонажа к проверенной боковой точке.
    if obstacleDetourGoal then
        local detourDistance = (hrp.Position - obstacleDetourGoal).Magnitude
        if detourDistance <= 3.0 then
            finishObstacleDetour(true)
        elseif now >= obstacleDetourUntil then
            finishObstacleDetour(false)
        else
            issueMoveTo(hum, obstacleDetourGoal, now)
            if hum.FloorMaterial ~= Enum.Material.Air and (now - lastJumpTime) >= JUMP_COOLDOWN then
                local front = workspace:Raycast(hrp.Position + Vector3.new(0, 2, 0), (obstacleDetourGoal - hrp.Position).Unit * 3, rayParams)
                if front then lastJumpTime = now; hum.Jump = true end
            end
            return
        end
    end

    -- Во время бокового манёвра не пытаемся идти против ленты к монете.
    if conveyorEscapeDirection and now < conveyorEscapeUntil then
        if conveyorEscapeGoal then
            issueMoveTo(hum, conveyorEscapeGoal, now)
        end
        return
    elseif conveyorEscapeDirection then
        conveyorEscapeDirection = nil
        conveyorEscapeGoal = nil
        conveyorEscapeUntil = 0
        forceRepath = true
        currentWaypoints = {}
        waypointIndex = 1
        lastMoveToPos = nil
        lastMoveToTime = 0
    end

    -- Управление скоростью против конвейера/отталкивания
    if now < speedBoostUntil then
        local boost = math.max(baseWalkSpeed, 28)
        if hum.WalkSpeed < boost then
            pcall(function() hum.WalkSpeed = boost end)
        end
    else
        if pushbackTimer > 0 then
            pushbackTimer = 0
            if baseWalkSpeed and hum.WalkSpeed ~= baseWalkSpeed then
                pcall(function() hum.WalkSpeed = baseWalkSpeed end)
            end
        end
    end

    -- Если почти у цели — постоянно давим прямо на монету, даже если сносит
    if dist3DTarget < 6.0 and math.abs(diffTarget.Y) <= MAX_STEP_UP then
        local flat = Vector3.new(diffTarget.X, 0, diffTarget.Z)
        if flat.Magnitude > 0.1 then
            issueMoveTo(hum, targetPos, now)
        else
            hum:MoveTo(hrp.Position)
            lastMoveToPos = nil
            lastMoveToTime = 0
        end
        if diffTarget.Y > NORMAL_STEP and hum.FloorMaterial ~= Enum.Material.Air and (now - lastJumpTime) >= JUMP_COOLDOWN then
            lastJumpTime = now
            hum.Jump = true
        end
        return
    end

    -- Не перестраиваем путь по таймеру: это сбрасывало движение.
    -- Новый маршрут нужен только при смене цели, застревании или исчерпании точек.
    local needRepath = forceRepath
        or #currentWaypoints == 0
        or waypointIndex > #currentWaypoints

    if needRepath and (now - lastRepathTime) >= REPATH_COOLDOWN then
        forceRepath = false
        lastRepathTime = now
        local path, reached = findPathAStar(hrp.Position, targetPos)
        if not path or #path == 0 then
            stuckCoins[currentTarget] = now + STUCK_COOLDOWN
            setTargetCoin(nil)
            hum:Move(Vector3.zero, false)
            clearPathVisual()
            return
        end
        if not reached and #path <= 1 and dist3DTarget > 10 then
            stuckCoins[currentTarget] = now + STUCK_COOLDOWN
            setTargetCoin(nil)
            hum:Move(Vector3.zero, false)
            clearPathVisual()
            return
        end
        currentWaypoints = path
        waypointIndex = 1
        stuckCounter = 0
        aiRegisterRoute(currentWaypoints, targetPos, dist3DTarget, currentTarget)
        lastMovePos = hrp.Position
        lastMoveCheckTime = now
        if pathEnabled then
            drawPathVisual(hrp.Position, currentWaypoints)
        end
    end

    if activeRouteSignature then
        local currentDistance = (hrp.Position - targetPos).Magnitude
        if currentDistance + 1.0 < activeRouteBestDistance then
            activeRouteBestDistance = currentDistance
            lastRouteProgressTime = now
            local rec = aiMemory.routes and aiMemory.routes[activeRouteSignature]
            if rec then rec.bestDistance = math.min(tonumber(rec.bestDistance) or currentDistance, currentDistance) end
        end
    end

    while waypointIndex <= #currentWaypoints do
        local wp = currentWaypoints[waypointIndex]
        local distXZ = Vector3.new(hrp.Position.X - wp.pos.X, 0, hrp.Position.Z - wp.pos.Z).Magnitude
        local distY = math.abs(hrp.Position.Y - wp.pos.Y)
        if distXZ < WAYPOINT_REACH_DIST and distY < 3.5 then
            aiRecord(wp.pos, true)
            stationarySeconds = 0
            stationaryPenaltyApplied = false
            waypointIndex += 1
        else
            break
        end
    end

    local wp = (waypointIndex <= #currentWaypoints) and currentWaypoints[waypointIndex] or nil
    local aimPos = wp and wp.pos or targetPos
    local aimJump = wp and wp.jump or false

    local diff = aimPos - hrp.Position
    local flat = Vector3.new(diff.X, 0, diff.Z)

    if flat.Magnitude > 0.15 then
        -- Используем MoveTo для конкретной точки маршрута.
        issueMoveTo(hum, aimPos, now)

        -- Проверка прыжка через уступ/препятствие перед нами
        if (aimJump or diff.Y > 1.8) and flat.Magnitude < 5.5 then
            if hum.FloorMaterial ~= Enum.Material.Air and (now - lastJumpTime) >= JUMP_COOLDOWN then
                lastJumpTime = now
                hum.Jump = true
            end
        end
    else
        hum:MoveTo(hrp.Position)
        lastMoveToPos = nil
        lastMoveToTime = 0
    end
end

-- ================= ГЛАВНЫЙ ЦИКЛ =================
local statusLabel
local function setStatus(text)
    if statusLabel and statusLabel.Parent then
        statusLabel.Text = text
    end
end

local function botLoop()
    while not destroyed do
        if isRunning then
            ensureInitialized()
            processMovement()
            aiSaveMemory(false)

            local totalCoins = 0
            for coin in pairs(coinCache) do
                if coin and coin.Parent and isCoinObject(coin) then totalCoins += 1 end
            end

            if currentTarget and currentTarget.Parent then
                local pos = getCoinPosition(currentTarget)
                local _, hrp = getCharacterParts()
                if pos and hrp then
                    setStatus("Монет: " .. totalCoins .. "\nЦель: зелёная (" .. math.floor((hrp.Position - pos).Magnitude) .. " студов)\nAI: штрафы " .. tostring(aiMemory.stats.penaltyPoints or 0) .. " | повторы " .. tostring(aiMemory.stats.repeatedRoutes or 0) .. " | обходы " .. tostring(aiMemory.stats.obstacleLessons or 0))
                end
            elseif totalCoins == 0 then
                setStatus("Монет не найдено!\nПроверьте имя/папку монет\nAI: " .. aiStatus)
            else
                setStatus("Монет: " .. totalCoins .. "\nИщу доступную...\nAI: " .. aiStatus)
            end
        else
            local hum = getCharacterParts()
            if hum then
                pcall(function()
                    hum:Move(Vector3.zero, false)
                    if baseWalkSpeed then hum.WalkSpeed = baseWalkSpeed end
                end)
            end
        end
        task.wait(LOOP_DELAY)
    end
end

-- ================= TP MODULE v7.0 (ВОССТАНОВЛЕННЫЙ) =================
-- Клиентская телепортация не гарантирует серверный сбор монеты.
local TELEPORT_HEIGHT = 3
local TELEPORT_WAIT = 0.45
local TELEPORT_COIN_COOLDOWN = 1.5

local tpBusy = false

local function getNearestTPCoin()
    ensureInitialized()
    local _, hrp = getCharacterParts()
    if not hrp then return nil end

    local now = tick()
    local bestCoin, bestDistance = nil, math.huge
    local stale = {}

    for coin in pairs(coinCache) do
        if not coin or not coin.Parent or not isCoinObject(coin) then
            table.insert(stale, coin)
        else
            local pos = getCoinPosition(coin)
            if pos then
                local dist = (hrp.Position - pos).Magnitude
                local blockedUntil = tpCoinCooldowns[coin] or 0
                if dist <= SEARCH_RADIUS and now >= blockedUntil and dist < bestDistance then
                    bestCoin, bestDistance = coin, dist
                end
            end
        end
    end

    for _, coin in ipairs(stale) do
        removeCoin(coin)
        tpCoinCooldowns[coin] = nil
    end

    return bestCoin, bestDistance
end

local function teleportToCoin(coin)
    if tpBusy or not tpEnabled or destroyed or not coin or not coin.Parent then
        return false
    end

    local humanoid, hrp = getCharacterParts()
    local pos = getCoinPosition(coin)
    if not humanoid or humanoid.Health <= 0 or not hrp or not pos then
        return false
    end

    local now = tick()
    local interval = math.max(0.05, tonumber(tpInterval) or 0.45)
    if now - tpLastTeleport < interval then
        return false
    end

    tpBusy = true
    local rotation = hrp.CFrame - hrp.Position
    local destination = pos + Vector3.new(0, TELEPORT_HEIGHT, 0)
    local targetCFrame = CFrame.new(destination) * rotation

    local ok = pcall(function()
        -- Перемещаем всю модель персонажа, а не только отдельную деталь.
        local character = player.Character
        if not character or not character.Parent then
            error("Character unavailable")
        end
        character:PivotTo(targetCFrame)
    end)

    if ok then
        tpLastTeleport = tick()
        tpCoinCooldowns[coin] = tpLastTeleport + TELEPORT_COIN_COOLDOWN
        currentTarget = coin
        refreshCoinAdornment(coin)
        task.wait(TELEPORT_WAIT)
    end

    tpBusy = false
    return ok
end

local function tpLoop()
    while not destroyed do
        if tpEnabled and tpAutoFarm then
            local coin = getNearestTPCoin()
            if coin then
                local moved = teleportToCoin(coin)
                if not moved then
                    task.wait(0.12)
                end
            else
                -- Повторное сканирование помогает найти монеты, появившиеся позже.
                if tick() - lastScanTime >= RESCAN_INTERVAL then
                    scanSafe()
                end
                task.wait(0.25)
            end
        else
            task.wait(0.1)
        end

        -- Не ждём интервал дважды: TELEPORT_WAIT уже выдержан внутри teleportToCoin.
        if tpEnabled and tpAutoFarm then
            task.wait(math.max(0.05, tonumber(tpInterval) or 0.45))
        end
    end
end

-- ================= ЕДИНОЕ ФИОЛЕТОВО-ЧЁРНОЕ GUI =================
local function attachScreenGui(gui)
    -- Сначала пробуем защищённый контейнер executor (если он доступен).
    local okGet, gethuiFn = pcall(function() return gethui end)
    if okGet and type(gethuiFn) == "function" then
        local okHui, hui = pcall(gethuiFn)
        if okHui and hui then
            local okParent = pcall(function() gui.Parent = hui end)
            if okParent and gui.Parent == hui then
                return true, "gethui"
            end
        end
    end

    -- Стандартный и наиболее совместимый вариант для Roblox GUI.
    local okPlayerGui, playerGui = pcall(function()
        return player:WaitForChild("PlayerGui", 10)
    end)
    if okPlayerGui and playerGui then
        local okParent = pcall(function() gui.Parent = playerGui end)
        if okParent and gui.Parent == playerGui then
            return true, "PlayerGui"
        end
    end

    -- Последний запасной вариант для executor, разрешающего CoreGui.
    local okCore, coreGui = pcall(function()
        return game:GetService("CoreGui")
    end)
    if okCore and coreGui then
        local okParent = pcall(function() gui.Parent = coreGui end)
        if okParent and gui.Parent == coreGui then
            return true, "CoreGui"
        end
    end

    return false, "Не удалось поместить ScreenGui ни в gethui, ни в PlayerGui, ни в CoreGui"
end

local PURPLE = Color3.fromRGB(142, 76, 255)
local PURPLE_DARK = Color3.fromRGB(75, 35, 130)
local BLACK = Color3.fromRGB(17, 15, 23)
local PANEL = Color3.fromRGB(29, 25, 38)
local MUTED = Color3.fromRGB(91, 83, 108)
local WHITE = Color3.fromRGB(245, 241, 255)
local GREEN = Color3.fromRGB(43, 170, 95)
local RED = Color3.fromRGB(165, 55, 70)
local language = "RU"
local activeTab = "LEGIT"
local screenGui = Instance.new("ScreenGui")
screenGui.Name = "CoinBotUnifiedUI"
screenGui.ResetOnSpawn = false
screenGui.IgnoreGuiInset = true
screenGui.DisplayOrder = 999999
screenGui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
screenGui.Enabled = true

local guiAttached, guiParentName = attachScreenGui(screenGui)
if not guiAttached then
    warn("[CoinBot] GUI не создан: " .. tostring(guiParentName))
    screenGui:Destroy()
    return
end
warn("[CoinBot] GUI подключён через " .. tostring(guiParentName))

local function corner(obj, radius)
    local c = Instance.new("UICorner")
    c.CornerRadius = UDim.new(0, radius or 8)
    c.Parent = obj
    return c
end
local function makeLabel(parent, text, size, pos, fontSize, color)
    local o = Instance.new("TextLabel")
    o.BackgroundTransparency = 1
    o.Size = size
    o.Position = pos
    o.Font = Enum.Font.Gotham
    o.TextSize = fontSize or 13
    o.TextColor3 = color or WHITE
    o.TextXAlignment = Enum.TextXAlignment.Left
    o.Text = text
    o.Parent = parent
    return o
end
local function makeButton(parent, text, size, pos, color)
    local b = Instance.new("TextButton")
    b.Size, b.Position = size, pos
    b.BackgroundColor3 = color or PURPLE_DARK
    b.TextColor3 = WHITE
    b.Font = Enum.Font.GothamBold
    b.TextSize = 12
    b.Text = text
    b.AutoButtonColor = true
    b.Parent = parent
    corner(b, 7)
    return b
end

local frame = Instance.new("Frame")
frame.Name = "MainFrame"
frame.Size = UDim2.new(0, 620, 0, 430)
frame.Position = UDim2.new(0.5, -310, 0.5, -215)
frame.BackgroundColor3 = BLACK
frame.BorderSizePixel = 0
frame.Visible = false
frame.Parent = screenGui
corner(frame, 12)
local stroke = Instance.new("UIStroke")
stroke.Color = PURPLE
stroke.Thickness = 1.5
stroke.Parent = frame

local top = Instance.new("Frame")
top.Size = UDim2.new(1, 0, 0, 46)
top.BackgroundColor3 = Color3.fromRGB(35, 25, 51)
top.BorderSizePixel = 0
top.Parent = frame
corner(top, 12)
local headerTitle = makeLabel(top, "COINBOT", UDim2.new(0, 180, 1, 0), UDim2.new(0, 16, 0, 0), 16, WHITE)
headerTitle.Font = Enum.Font.GothamBold
local langBtn = makeButton(top, "RU / ENG", UDim2.new(0, 82, 0, 28), UDim2.new(1, -122, 0, 9), PURPLE_DARK)
local closeBtn = makeButton(top, "×", UDim2.new(0, 30, 0, 28), UDim2.new(1, -38, 0, 9), RED)

local side = Instance.new("Frame")
side.Size = UDim2.new(0, 178, 1, -58)
side.Position = UDim2.new(0, 10, 0, 52)
side.BackgroundColor3 = PANEL
side.BorderSizePixel = 0
side.Parent = frame
corner(side, 9)
local legitTabBtn = makeButton(side, "Легит (бот)", UDim2.new(1, -16, 0, 42), UDim2.new(0, 8, 0, 12), PURPLE)
local tpTabBtn = makeButton(side, "ТП (высокий шанс бана)", UDim2.new(1, -16, 0, 52), UDim2.new(0, 8, 0, 62), PURPLE_DARK)
local discordSmall = makeLabel(side, "Snowflake Coins", UDim2.new(1, -16, 0, 24), UDim2.new(0, 8, 1, -34), 10, MUTED)

local content = Instance.new("Frame")
content.Size = UDim2.new(1, -202, 1, -68)
content.Position = UDim2.new(0, 192, 0, 56)
content.BackgroundColor3 = PANEL
content.BorderSizePixel = 0
content.Parent = frame
corner(content, 9)
local pageTitle = makeLabel(content, "Легит (бот)", UDim2.new(1, -24, 0, 32), UDim2.new(0, 14, 0, 8), 16, WHITE)
pageTitle.Font = Enum.Font.GothamBold
statusLabel = makeLabel(content, "Готов к работе", UDim2.new(1, -24, 0, 34), UDim2.new(0, 14, 1, -42), 10, MUTED)
statusLabel.TextWrapped = true

local legitPage = Instance.new("Frame")
legitPage.Size = UDim2.new(1, -20, 1, -92)
legitPage.Position = UDim2.new(0, 10, 0, 44)
legitPage.BackgroundTransparency = 1
legitPage.Parent = content
local tpPage = legitPage:Clone()
tpPage.Name = "TPPage"
tpPage.Parent = content
tpPage.Visible = false

local function updateAdornmentModes()
    hitboxEnabled = legitHitboxEnabled or tpHitboxEnabled
    if hitboxEnabled then
        ensureInitialized()
        cleanCoinCache()
        for coin in pairs(coinCache) do
            if coin and coin.Parent and isCoinObject(coin) then refreshCoinAdornment(coin) end
        end
    else
        clearAllAdornments()
    end
end

local function makeToggle(parent, y, ru, en, getter, setter)
    local label = makeLabel(parent, language == "RU" and ru or en, UDim2.new(0.68, -8, 0, 32), UDim2.new(0, 8, 0, y), 12, WHITE)
    local button = makeButton(parent, "", UDim2.new(0, 82, 0, 28), UDim2.new(1, -90, 0, y + 1), MUTED)
    local function refresh()
        local on = getter()
        button.Text = on and (language == "RU" and "ВКЛ" or "ON") or (language == "RU" and "ВЫКЛ" or "OFF")
        button.BackgroundColor3 = on and GREEN or MUTED
        label.Text = language == "RU" and ru or en
    end
    button.MouseButton1Click:Connect(function()
        setter(not getter())
        refresh()
    end)
    refresh()
    return refresh
end

local function makeSlider(parent, y, ru, en, minV, maxV, initial, callback, suffix)
    local label = makeLabel(parent, "", UDim2.new(1, -18, 0, 20), UDim2.new(0, 8, 0, y), 11, WHITE)
    local track = Instance.new("TextButton")
    track.Text = ""
    track.AutoButtonColor = false
    track.Size = UDim2.new(1, -20, 0, 10)
    track.Position = UDim2.new(0, 10, 0, y + 26)
    track.BackgroundColor3 = Color3.fromRGB(65, 57, 78)
    track.BorderSizePixel = 0
    track.Parent = parent
    corner(track, 6)
    local fill = Instance.new("Frame")
    fill.Size = UDim2.new(0, 0, 1, 0)
    fill.BackgroundColor3 = PURPLE
    fill.BorderSizePixel = 0
    fill.Parent = track
    corner(fill, 6)
    local knob = Instance.new("Frame")
    knob.Size = UDim2.new(0, 14, 0, 14)
    knob.AnchorPoint = Vector2.new(0.5, 0.5)
    knob.Position = UDim2.new(0, 0, 0.5, 0)
    knob.BackgroundColor3 = WHITE
    knob.BorderSizePixel = 0
    knob.Parent = track
    corner(knob, 8)
    local value = initial
    local dragging = false
    local function setValue(v)
        value = math.clamp(math.floor(v + 0.5), minV, maxV)
        local alpha = (value - minV) / (maxV - minV)
        fill.Size = UDim2.new(alpha, 0, 1, 0)
        knob.Position = UDim2.new(alpha, 0, 0.5, 0)
        label.Text = (language == "RU" and ru or en) .. ": " .. tostring(value) .. (suffix or "")
        callback(value)
    end
    local function setFromX(x)
        local alpha = math.clamp((x - track.AbsolutePosition.X) / math.max(1, track.AbsoluteSize.X), 0, 1)
        setValue(minV + alpha * (maxV - minV))
    end
    track.InputBegan:Connect(function(input)
        if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
            dragging = true
            setFromX(input.Position.X)
        end
    end)
    table.insert(connections, UserInputService.InputChanged:Connect(function(input)
        if dragging and (input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch) then
            setFromX(input.Position.X)
        end
    end))
    table.insert(connections, UserInputService.InputEnded:Connect(function(input)
        if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then dragging = false end
    end))
    setValue(initial)
    return function() setValue(value) end
end

local legitRefreshers = {}
local tpRefreshers = {}
local y = 8
legitRefreshers[#legitRefreshers+1] = makeToggle(legitPage, y, "Отображение пути бота", "Show bot path", function() return pathEnabled end, function(v)
    pathEnabled = v
    if not v then clearPathVisual() else forceRepath = true end
end)
y += 42
legitRefreshers[#legitRefreshers+1] = makeToggle(legitPage, y, "Хитбокс монеты", "Coin hitbox", function() return legitHitboxEnabled end, function(v)
    legitHitboxEnabled = v
    updateAdornmentModes()
end)
y += 36
legitRefreshers[#legitRefreshers+1] = makeSlider(legitPage, y, "Размер хитбокса", "Hitbox size", 1, 100, hitboxSizeValue, function(v)
    hitboxSizeValue = v
    hitboxPaddingScale = 0.1 + (v / 100) * 2.9
    updateAdornmentModes()
end, "%")
y += 58
legitRefreshers[#legitRefreshers+1] = makeToggle(legitPage, y, "Автофарм", "Auto farm", function() return isRunning end, function(v)
    isRunning = v
    if v then
        ensureInitialized()
        for k in pairs(stuckCoins) do stuckCoins[k] = nil end
        resetMovement()
        setStatus("Поиск монет...")
    else
        stopHumanoid()
        resetMovement()
        clearPathVisual()
        if currentTarget then
            local old = currentTarget
            currentTarget = nil
            refreshCoinAdornment(old)
        end
        setStatus("Автофарм выключен")
    end
end)
y += 42
legitRefreshers[#legitRefreshers+1] = makeSlider(legitPage, y, "Дальность поиска пути", "Bot search distance", 100, 600, SEARCH_RADIUS, function(v)
    SEARCH_RADIUS = v
end, " studs")
y += 58
legitRefreshers[#legitRefreshers+1] = makeToggle(legitPage, y, "Обучение AI", "AI learning", function() return aiLearningEnabled end, function(v)
    aiLearningEnabled = v
    setStatus(v and "Обучение AI включено" or "Обучение AI выключено")
end)

local ty = 8
local tpStatusRefresh
local function refreshTPHitbox()
    tpHitboxPaddingScale = 0.1 + (tpHitboxSizeValue / 100) * 2.9
    updateAdornmentModes()
end
tpRefreshers[#tpRefreshers+1] = makeToggle(tpPage, ty, "Телепортация", "Teleport", function() return tpEnabled end, function(v)
    tpEnabled = v
    if v and not tpAutoFarm then
        task.spawn(function()
            local coin = getNearestTPCoin()
            if coin then teleportToCoin(coin) else setStatus("Монеты не найдены") end
        end)
    end
    setStatus(v and "Телепортация разрешена" or "Телепортация выключена")
end)
ty += 42
tpRefreshers[#tpRefreshers+1] = makeSlider(tpPage, ty, "Скорость / интервал ТП", "Teleport interval", 0, 10, 1, function(v)
    tpInterval = v == 0 and 0.05 or v
end, " сек")
ty += 58
tpRefreshers[#tpRefreshers+1] = makeToggle(tpPage, ty, "Хитбокс монеты", "Coin hitbox", function() return tpHitboxEnabled end, function(v)
    tpHitboxEnabled = v
    refreshTPHitbox()
end)
ty += 36
tpRefreshers[#tpRefreshers+1] = makeSlider(tpPage, ty, "Размер хитбокса", "Hitbox size", 1, 100, tpHitboxSizeValue, function(v)
    tpHitboxSizeValue = v
    refreshTPHitbox()
end, "%")
ty += 58
tpRefreshers[#tpRefreshers+1] = makeToggle(tpPage, ty, "Автофарм (повторять ТП)", "Auto farm (repeat TP)", function() return tpAutoFarm end, function(v)
    tpAutoFarm = v
    if v then
        tpEnabled = true
        ensureInitialized()
        setStatus("Автофарм ТП включён")
    else
        setStatus("Автофарм ТП выключен")
    end
    for _, refresh in ipairs(tpRefreshers) do
        refresh()
    end
end)

local function showTab(tab)
    activeTab = tab
    local isLegit = tab == "LEGIT"
    legitPage.Visible = isLegit
    tpPage.Visible = not isLegit
    pageTitle.Text = isLegit and (language == "RU" and "Легит (бот)" or "Legit bot") or (language == "RU" and "ТП (высокий шанс бана)" or "Teleport (high ban risk)")
    legitTabBtn.BackgroundColor3 = isLegit and PURPLE or PURPLE_DARK
    tpTabBtn.BackgroundColor3 = not isLegit and PURPLE or PURPLE_DARK
end
legitTabBtn.MouseButton1Click:Connect(function() showTab("LEGIT") end)
tpTabBtn.MouseButton1Click:Connect(function() showTab("TP") end)
langBtn.MouseButton1Click:Connect(function()
    language = language == "RU" and "ENG" or "RU"
    legitTabBtn.Text = language == "RU" and "Легит (бот)" or "Legit bot"
    tpTabBtn.Text = language == "RU" and "ТП (высокий шанс бана)" or "Teleport (high ban risk)"
    langBtn.Text = language == "RU" and "RU / ENG" or "ENG / RU"
    showTab(activeTab)
    for _, fn in ipairs(legitRefreshers) do fn() end
    for _, fn in ipairs(tpRefreshers) do fn() end
end)

-- Приветственное окно Discord
local welcome = Instance.new("Frame")
welcome.Size = UDim2.new(0, 360, 0, 190)
welcome.Position = UDim2.new(0.5, -180, 0.5, -95)
welcome.BackgroundColor3 = BLACK
welcome.BorderSizePixel = 0
welcome.Parent = screenGui
corner(welcome, 12)
local ws = Instance.new("UIStroke") ws.Color = PURPLE ws.Thickness = 2 ws.Parent = welcome
local welcomeTitle = makeLabel(welcome, "Загляни в наш Discord!", UDim2.new(1, -24, 0, 44), UDim2.new(0, 12, 0, 20), 19, WHITE)
welcomeTitle.TextXAlignment = Enum.TextXAlignment.Center
welcomeTitle.Font = Enum.Font.GothamBold
local welcomeInfo = makeLabel(welcome, "Новости, обновления и общение", UDim2.new(1, -24, 0, 28), UDim2.new(0, 12, 0, 66), 12, MUTED)
welcomeInfo.TextXAlignment = Enum.TextXAlignment.Center
local copyBtn = makeButton(welcome, "Скопировать ссылку", UDim2.new(1, -48, 0, 42), UDim2.new(0, 24, 0, 112), PURPLE)
copyBtn.MouseButton1Click:Connect(function()
    local copied = false
    if type(setclipboard) == "function" then copied = pcall(setclipboard, "https://discord.gg/TqFg6qrJa") end
    if not copied then
        pcall(function() game:GetService("StarterGui"):SetCore("SendNotification", {Title="Discord", Text="Ссылка: discord.gg/TqFg6qrJa", Duration=5}) end)
    end
    copyBtn.Text = copied and "Скопировано" or "Ссылка: discord.gg/TqFg6qrJa"
    copyBtn.BackgroundColor3 = GREEN
    task.wait(0.45)
    welcome.Visible = false
    frame.Visible = true
    showTab("LEGIT")
end)

-- Перетаскивание главного окна за верхнюю панель
local dragging, dragStart, startPos = false, nil, nil
top.InputBegan:Connect(function(input)
    if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
        dragging = true
        dragStart = input.Position
        startPos = frame.Position
        input.Changed:Connect(function() if input.UserInputState == Enum.UserInputState.End then dragging = false end end)
    end
end)
table.insert(connections, UserInputService.InputChanged:Connect(function(input)
    if dragging and (input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch) then
        local delta = input.Position - dragStart
        frame.Position = UDim2.new(startPos.X.Scale, startPos.X.Offset + delta.X, startPos.Y.Scale, startPos.Y.Offset + delta.Y)
    end
end))
-- ================= ПОЛНОЕ ОТКЛЮЧЕНИЕ =================
env.CoinBotCleanup = function()
    if destroyed then return end
    aiSaveMemory(true)
    destroyed = true
    isRunning = false
    hitboxEnabled = false
    pathEnabled = false
    tpEnabled = false
    tpAutoFarm = false
    tpBusy = false
    tpHitboxEnabled = false
    legitHitboxEnabled = false

    stopHumanoid()
    clearPathVisual()
    clearAllAdornments()

    for _, conn in ipairs(connections) do
        pcall(function() conn:Disconnect() end)
    end
    connections = {}

    if pathFolder then
        pcall(function() pathFolder:Destroy() end)
        pathFolder = nil
    end
    if screenGui then
        pcall(function() screenGui:Destroy() end)
        screenGui = nil
    end
    env.CoinBotCleanup = nil
end

closeBtn.MouseButton1Click:Connect(function()
    env.CoinBotCleanup()
end)

-- ================= СТАРТ =================
task.spawn(botLoop)
-- TP-цикл обязателен: без него работал только разовый TP из обработчика кнопки.
task.spawn(tpLoop)