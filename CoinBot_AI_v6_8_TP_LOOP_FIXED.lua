--[[
    CoinBot AI v10.14.26 STAIR ROUTE COMMITMENT + PENALTY REWORK
    Based on v10.8. Fixes v10.9 startup local-register pressure by grouping high-target navigation settings and helpers. Strict coin detection and 3-stud wall backstep retained. Elevated targets trigger a search for walkable approach surfaces; repeated vertical jumps at high targets are suppressed. Gameplay features remain OFF until manually enabled.
    Initialization errors are reported with a clear [CoinBot] message.
]]
local function CoinBotBoot()
local getgenvFn = (type(getgenv) == "function") and getgenv or nil
local env
if getgenvFn then
    local ok, result = pcall(getgenvFn)
    if ok and type(result) == "table" then env = result end
end
if not env then env = _G end
if type(env) ~= "table" then
    warn("[CoinBot] START ERROR: executor environment is unavailable")
    return
end
if type(env.CoinBotCleanup) == "function" then pcall(env.CoinBotCleanup) end
local myToken = {}
env.CoinBotToken = myToken

local Players = game:GetService("Players")
local UIS = game:GetService("UserInputService")
local CS = game:GetService("CollectionService")
local HS = game:GetService("HttpService")
local PathfindingService = game:GetService("PathfindingService")

local player = Players.LocalPlayer
local camera = workspace.CurrentCamera

-- ===== НАСТРОЙКИ =====
local SEARCH_RADIUS = 600
local CELL_SIZE = 2
local MAX_ASTAR_NODES = 260
local WINDOW_RADIUS = 14 -- Более точная сетка A*: сохраняем достаточную длину локального поиска
local WAYPOINT_REACH_DIST = 2.25
local STUCK_COOLDOWN = 12
local LOOP_DELAY = 0.16 -- Сниженная нагрузка: около 6 циклов в секунду
local REPATH_COOLDOWN = 2.2
local JUMP_COOLDOWN = 0.85
local RESCAN_INTERVAL = 15.0
local NATIVE_PATH_COOLDOWN = 1.5

local MAX_STEP_UP = 8.0
local NORMAL_STEP = 2.0
local MAX_DROP = 14.0
local MAX_JUMP_OBSTACLE_HEIGHT = 5.5

local PROGRESS_WINDOW = 1.5
local PROGRESS_MIN_STUDS = 5.0
local MAX_STUCK_JUMPS = 5
local JUMP_REACHABLE_UP = 8.0
local JUMP_REACHABLE_DOWN = 12.0
-- Keep high-target navigation helpers in one table to avoid exhausting
-- the executor/Luau local-register limit in this large single boot function.
local highTargetRoute = {
    maxY = 8.0,
    radii = {3.5, 4.5, 5.5},
    angles = 8,
}
local FAILED_COIN_COOLDOWN = 25.0
local CONVEYOR_INCREASE_STUDS = 1.5
-- Conveyor escape state is kept in the existing navigation table to avoid
-- adding more locals to the large boot function.
highTargetRoute.conveyorLastPosition = nil
highTargetRoute.conveyorLastSample = 0
highTargetRoute.conveyorCooldownUntil = 0
highTargetRoute.conveyorJumpIssued = false
highTargetRoute.stationarySince = 0
highTargetRoute.stationaryLastPos = nil
highTargetRoute.stationaryTarget = nil
highTargetRoute.stationaryStartDistance = nil
highTargetRoute.lastPenaltyAt = 0
highTargetRoute.conveyorDetourActive = false
highTargetRoute.conveyorDetourUntil = 0
highTargetRoute.lastScoredJumpAt = 0
highTargetRoute.routeRepathCount = 0
highTargetRoute.routeBuildCount = 0
highTargetRoute.lastRouteBuildDistance = nil
highTargetRoute.routePenaltyIssued = false
highTargetRoute.currentRouteIsLearned = false

local COIN_MAX_DIM = 8.0 -- Не принимать крупные площадки/блоки за монеты
local COIN_MAX_AREA = 90.0
local COIN_MIN_THICKNESS = 1.0
local COIN_MAX_PLATE_SPAN = 7.0
local COIN_VISUAL_MAX_DIM = 6.0 -- оставлено для совместимости; цвет больше не используется как признак монеты

local HITBOX_PADDING = Vector3.new(2.2,2.2,2.2)
local TARGET_PADDING = Vector3.new(3.2,3.2,3.2)
local RED_COLOR = Color3.fromRGB(255,65,65)
local GREEN_COLOR = Color3.fromRGB(0,255,130)
local MAX_PATH_PARTS = 50
local PATH_SUBDIV = 2.0 -- Визуальный шаг линии вдвое короче: примерно 2:1 к прежнему маршруту
local HITBOX_BATCH = 5
local HITBOX_BATCH_INTERVAL = 0.15

local AI_MEMORY_FILE = "CoinBotAI_v11_memory.json"
local AI_SAVE_INTERVAL = 20
local AI_MAX_CELLS = 800
local AI_FAILURE_WEIGHT = 5.0
local AI_SUCCESS_REWARD = 1.4
local PENALTY_REWARD_ON_COIN = 1
local PENALTY_STATIONARY_SECONDS = 3.0
local PENALTY_STATIONARY_AMOUNT = 5
local PENALTY_TIMEOUT_AMOUNT = 2
local PENALTY_ROUTE_SWITCH_AMOUNT = 1
local PENALTY_MIN_MOVEMENT = 0.35
local PENALTY_ROUTE_SWITCH_LIMIT = 3

-- Распознаём только конкретные имена монет/тегов и точные имена папок.
-- Общие слова вроде "winter", "pickup", "reward", "token" намеренно исключены:
-- они часто встречаются у декораций и частей карты.
local COIN_NAME_ROOTS = {
    "coin", "snowflakecoin", "wintercoin", "eventcoin", "snowcoin"
}
local COIN_FOLDER_NAMES = {
    coins=true, snowflakecoins=true, eventcoins=true, wintercoins=true, snowcoins=true
}
local BAD_KEYWORDS = {
    "board","leader","leaderboard","sign","rank","table","screen",
    "shop","store","button","pad","trigger","spawn","npc","stats","wall",
    "platform","plat","floor","base","island","terrain","bridge"
}
local KNOWN_FOLDERS = {
    "Coins","SnowflakeCoins","EventCoins","Collectibles",
    "WinterCoins","SnowCoins","Pickups","Rewards"
}
local CONTAINER_NAMES = {
    "Game","Map","Zones","Event","Events","Items","Drops","Islands","World"
}

-- ===== СОСТОЯНИЕ =====
local isRunning = false
local pathEnabled = false
local aiLearningEnabled = false
local legitHitboxEnabled = false
local tpHitboxEnabled = false
local hitboxEnabled = false
local hitboxSizeValue = 50
local hitboxPaddingScale = 1.0
local tpHitboxSizeValue = 50
local tpHitboxPaddingScale = 1.0
local tpEnabled = false
local tpAutoFarm = false
local tpInterval = 0.45
local tpLastTeleport = 0
local tpCoinCooldowns = {}
local tpBusy = false
-- Безопасный запуск: никакая игровая функция не включается автоматически.
isRunning = false
pathEnabled = false
aiLearningEnabled = false
legitHitboxEnabled = false
tpHitboxEnabled = false
hitboxEnabled = false
tpEnabled = false
tpAutoFarm = false
local destroyed = false
local TELEPORT_HEIGHT = 3
local TELEPORT_WAIT = 0.45
local TELEPORT_COIN_COOLDOWN = 1.5

local initializedWatchers = false
local hasScannedOnce = false
local scanInProgress = false
local lastScanTime = 0
local lastSortTime = 0
local sortedCoinsCache = {}
local lastHitboxProcess = 0
local lastNativePathTime = 0
local lastVisualTime = 0
local lastVisualWaypoint = -1
local lastVisualTarget = nil

local runtimeLoopRunning = false
local tpLoopRunning = false

local coinCache = {}
local coinLastPos = {}
local coinKeyCache = {}
local stuckCoins = {}
local connections = {}
local coinAdornments = {}
local hitboxQueue = {}
local hitboxQueued = {}
local coinCheckCache = setmetatable({}, {__mode="k"})
local coinPartCache = setmetatable({}, {__mode="k"})
local pathFolder, pathPool = nil, nil

local currentTarget = nil
-- Store timeout state in the existing navigation table to avoid adding boot-scope locals.
highTargetRoute.targetStartedAt = 0
highTargetRoute.targetTimeout = 40.0
highTargetRoute.routeStartPosition = nil
local currentWaypoints = {}
local waypointIndex = 1
local lastRepathTime = 0
local forceRepath = false
local lastMovePos = Vector3.zero
local lastMoveCheckTime = 0
local lastJumpTime = 0
local lastObstacleJumpCheck = 0

-- Wall recovery: step back, then jump forward along the current route.
local wallRecovery = nil
local wallRecoveryCooldownUntil = 0
local WALL_BACKSTEP_STUDS = 3.0
local WALL_BACKSTEP_TIMEOUT = 1.15
local WALL_JUMP_TIMEOUT = 4.5
local WALL_RECOVERY_COOLDOWN = 0.9
local beginWallRecovery

local progStartTime = 0
local progStartDist = math.huge
local stuckJumpCount = 0
local conveyorJumpModeUntil = 0
local conveyorDistCheckTime = 0
local conveyorDistPrev = math.huge

local penaltyPoints = 0
local baseWalkSpeed = nil
local lastMoveToPos = nil
local lastMoveToTime = 0

local floorCache = {}
local filterDirty = true
local rayParams = RaycastParams.new()
rayParams.FilterType = Enum.RaycastFilterType.Exclude
rayParams.IgnoreWater = true
rayParams.FilterDescendantsInstances = {}

local sharedPath = nil

local function getSharedPath()
    if sharedPath then return sharedPath end
    local ok, p = pcall(function()
        return PathfindingService:CreatePath({
            AgentRadius = 2,
            AgentHeight = 5,
            AgentCanJump = true,
            WaypointSpacing = 2
        })
    end)
    if ok and p then
        sharedPath = p
        pcall(function() sharedPath.CalculationSecondsTimeout = 1 end)
        return sharedPath
    end
    return nil
end

-- ===== ПАМЯТЬ =====
local aiMemory = {
    version = 12,
    cells = {},
    unreachable = {},
    routes = {}, -- до 10 измеренных маршрутов на каждую координату монеты
    stats = {success=0,failures=0,saves=0,penaltyPoints=0,routeSamples=0}
}
local aiLastSave = 0
local aiLoaded = false
local aiStorageAvailable = type(readfile) == "function" and type(writefile) == "function"
local aiStatus = "off"

local function aiCellKey(pos)
    return math.floor(pos.X / CELL_SIZE) .. "_" .. math.floor(pos.Z / CELL_SIZE)
end

local function aiRecord(pos, success)
    if not aiLearningEnabled or not aiLoaded or not pos then return end
    local key = aiCellKey(pos)
    local rec = aiMemory.cells[key] or {fail=0,win=0,seen=0}
    rec.seen = (rec.seen or 0) + 1
    if success then
        rec.win = math.min((rec.win or 0)+1,50)
        rec.fail = math.max((rec.fail or 0)-1,0)
        aiMemory.stats.success = (aiMemory.stats.success or 0)+1
    else
        rec.fail = math.min((rec.fail or 0)+1,30)
        aiMemory.stats.failures = (aiMemory.stats.failures or 0)+1
    end
    rec.updated = os.time()
    aiMemory.cells[key] = rec
    local count=0
    for _ in pairs(aiMemory.cells) do count+=1 end
    if count > AI_MAX_CELLS then
        local oldestKey, oldestTime = nil, math.huge
        for k,v in pairs(aiMemory.cells) do
            local t = tonumber(v.updated) or 0
            if t < oldestTime then oldestTime, oldestKey = t, k end
        end
        if oldestKey then aiMemory.cells[oldestKey]=nil end
    end
end

local function aiCellPenalty(pos)
    if not aiLearningEnabled or not aiLoaded then return 0 end
    local rec = aiMemory.cells[aiCellKey(pos)]
    if not rec then return 0 end
    local fail = tonumber(rec.fail) or 0
    local win = tonumber(rec.win) or 0
    return math.max(0, math.min(32, fail*AI_FAILURE_WEIGHT - win*AI_SUCCESS_REWARD))
end

local function ensureAILoaded()
    if aiLoaded then return end
    aiLoaded = true
    if not aiStorageAvailable then
        aiStatus = "session only"
        return
    end
    local ok, raw = pcall(readfile, AI_MEMORY_FILE)
    if not ok or type(raw) ~= "string" or raw == "" or #raw > 2*1024*1024 then
        aiStatus = "memory ok"
        return
    end
    local okd, dec = pcall(function() return HS:JSONDecode(raw) end)
    if okd and type(dec) == "table" and type(dec.cells) == "table" then
        aiMemory = dec
        aiMemory.stats = aiMemory.stats or {success=0,failures=0,saves=0}
        aiMemory.cells = aiMemory.cells or {}
        aiMemory.unreachable = aiMemory.unreachable or {}
        aiMemory.routes = aiMemory.routes or {}
        aiMemory.stats.routeSamples = aiMemory.stats.routeSamples or 0
        penaltyPoints = math.max(0, tonumber(aiMemory.stats.penaltyPoints) or 0)
        aiStatus = "memory loaded"
    else
        aiStatus = "memory ok"
    end
end

local function aiSaveMemory(force)
    if not aiLearningEnabled or not aiLoaded or not aiStorageAvailable then return false end
    local now = tick()
    if not force and now - aiLastSave < AI_SAVE_INTERVAL then return false end
    local oke, enc = pcall(function() return HS:JSONEncode(aiMemory) end)
    if not oke then aiStatus="encode error"; return false end
    local okw = pcall(writefile, AI_MEMORY_FILE, enc)
    if okw then
        aiLastSave = now
        aiMemory.stats.saves = (aiMemory.stats.saves or 0)+1
        aiStatus = "memory saved"
        return true
    end
    aiStatus="save error"
    return false
end

local function markFilterDirty() filterDirty = true end
local function applyRayFilterIfNeeded()
    if not filterDirty then return end
    filterDirty = false
    local list = {}
    if player.Character then table.insert(list, player.Character) end
    if pathFolder then table.insert(list, pathFolder) end
    for coin in pairs(coinCache) do if coin and coin.Parent then table.insert(list, coin) end end
    rayParams.FilterDescendantsInstances = list
end

-- ===== УТИЛИТЫ =====
local function getCharacterParts()
    local char = player.Character
    if not char then return nil,nil end
    return char:FindFirstChildOfClass("Humanoid"), char:FindFirstChild("HumanoidRootPart")
end

local function hasBadKeyword(s)
    if not s then return false end
    local l = s:lower()
    for _, b in ipairs(BAD_KEYWORDS) do if l:find(b,1,true) then return true end end
    return false
end

local function normalizeObjectName(s)
    return (tostring(s or ""):lower():gsub("[^%w]", ""))
end

local function hasCoinIdentityName(s)
    local n = normalizeObjectName(s)
    if n == "" then return false end
    for _, root in ipairs(COIN_NAME_ROOTS) do
        if n == root then return true end
        if n:match("^"..root.."%d+$") then return true end
        for _, suffix in ipairs({"part", "mesh", "model", "visual", "object"}) do
            if n == root..suffix or n:match("^"..root..suffix.."%d+$") then return true end
        end
    end
    return false
end

local function getEffectivePartSize(part)
    if not part or not part:IsA("BasePart") then return nil end
    local size = part.Size
    local mesh = part:FindFirstChildOfClass("SpecialMesh")
    if mesh then
        local scale = mesh.Scale
        size = Vector3.new(
            math.abs(size.X * scale.X),
            math.abs(size.Y * scale.Y),
            math.abs(size.Z * scale.Z)
        )
    end
    return size
end

local function isPlatformPart(part)
    if not part or not part:IsA("BasePart") then return false end
    local s = getEffectivePartSize(part) or part.Size
    local maxD = math.max(s.X, s.Y, s.Z)
    local minD = math.min(s.X, s.Y, s.Z)
    if maxD > COIN_MAX_DIM then return true end
    if minD < COIN_MIN_THICKNESS and maxD > COIN_MAX_PLATE_SPAN then return true end
    if maxD / math.max(minD, 0.1) > 7 then return true end
    return false
end

local function isBoardOrGui(obj)
    if not obj then return false end
    if obj:IsA("GuiObject") or obj:IsA("SurfaceGui") or obj:IsA("BillboardGui")
        or obj:IsA("TextLabel") or obj:IsA("TextButton") or obj:IsA("TextMesh") then return true end
    local check = obj
    for _=1,4 do
        if not check or check == workspace then break end
        if hasBadKeyword(check.Name) then return true end
        check = check.Parent
    end
    local textCount, sgCount, labelInsideGui = 0, 0, 0
    for _, ch in ipairs(obj:GetChildren()) do
        if ch:IsA("TextLabel") or ch:IsA("TextButton") or ch:IsA("TextMesh") or ch:IsA("TextBox") then
            textCount += 1
        elseif ch:IsA("SurfaceGui") or ch:IsA("ScreenGui") then
            sgCount += 1
            for _, g in ipairs(ch:GetChildren()) do
                if g:IsA("TextLabel") or g:IsA("TextButton") or g:IsA("TextBox") then labelInsideGui += 1 end
            end
        elseif ch:IsA("BillboardGui") then
            local inner=0
            for _,g in ipairs(ch:GetChildren()) do
                if g:IsA("TextLabel") or g:IsA("TextButton") or g:IsA("TextBox") then inner+=1 end
            end
            if inner >= 4 then return true end
        end
    end
    if textCount >= 4 or labelInsideGui >= 4 then return true end
    if sgCount >= 2 and textCount >= 2 then return true end
    if obj:IsA("Model") then
        for _, d in ipairs(obj:GetChildren()) do
            if d:IsA("BasePart") then
                for _,g in ipairs(d:GetChildren()) do
                    if g:IsA("TextLabel") then return true end
                end
            end
        end
    end
    return false
end

local function getObjectSize(obj)
    if obj:IsA("BasePart") then return getEffectivePartSize(obj) or obj.Size end
    if obj:IsA("Model") then
        local ok, size = pcall(function() return obj:GetExtentsSize() end)
        if ok and size then return size end
    end
    return nil
end

local function isInCoinFolder(obj)
    local p = obj and obj.Parent
    for _=1,5 do
        if not p or p == workspace then break end
        if COIN_FOLDER_NAMES[normalizeObjectName(p.Name)] then return true end
        p = p.Parent
    end
    return false
end

local function hasCoinTag(obj)
    if not obj then return false end
    for _, tag in ipairs({"Coin", "SnowflakeCoin", "EventCoin"}) do
        if CS:HasTag(obj, tag) then return true end
    end
    return CS:HasTag(obj, "Pickup") and hasCoinIdentityName(obj.Name)
end

local function isReasonableCoinSize(obj)
    local size = getObjectSize(obj)
    if not size then return false end
    local maxDim = math.max(size.X,size.Y,size.Z)
    local minDim = math.min(size.X,size.Y,size.Z)
    if maxDim > COIN_MAX_DIM then return false end
    if minDim < COIN_MIN_THICKNESS and maxDim > COIN_MAX_PLATE_SPAN then return false end
    if maxDim / math.max(minDim,0.1) > 6 then return false end
    if size.X*size.Y > COIN_MAX_AREA or size.X*size.Z > COIN_MAX_AREA or size.Y*size.Z > COIN_MAX_AREA then return false end
    return true
end

local function isCoinObject(obj)
    if not obj or not obj.Parent then return false end
    local cached = coinCheckCache[obj]
    if cached ~= nil then return cached end

    local result = false
    local isPart = obj:IsA("BasePart")
    local isModel = obj:IsA("Model")
    if (isPart or isModel)
        and not (player.Character and obj:IsDescendantOf(player.Character))
        and obj ~= pathFolder
        and not isBoardOrGui(obj)
        and isReasonableCoinSize(obj) then

        local directNameMatch = hasCoinIdentityName(obj.Name)
        local tagMatch = hasCoinTag(obj)
        local folderMatch = isInCoinFolder(obj)
        local hasIdentity = directNameMatch or tagMatch or folderMatch

        if hasIdentity then
            if isPart then
                -- Папка Coins сама по себе не делает твёрдый элемент карты монетой.
                result = not isPlatformPart(obj) and (directNameMatch or tagMatch or (folderMatch and not obj.CanCollide))
            else
                -- Модель должна содержать компактную деталь-монету.
                -- Если модель найдена только по папке, её деталь должна быть CanCollide=false.
                local strongModelIdentity = directNameMatch or tagMatch
                for _, d in ipairs(obj:GetDescendants()) do
                    if d:IsA("BasePart")
                        and not isBoardOrGui(d)
                        and not isPlatformPart(d)
                        and isReasonableCoinSize(d) then
                        local partNamedCoin = hasCoinIdentityName(d.Name)
                        local partTaggedCoin = hasCoinTag(d)
                        if partNamedCoin or partTaggedCoin or (folderMatch and (strongModelIdentity or not d.CanCollide)) then
                            result = true
                            break
                        end
                    end
                end
            end
        end
    end

    coinCheckCache[obj] = result
    return result
end

local function getCoinPart(coin)
    if not coin or not coin.Parent then return nil end
    local cached = coinPartCache[coin]
    if cached and cached.Parent and not isPlatformPart(cached) then return cached end

    local part = nil
    if coin:IsA("BasePart") then
        if not isPlatformPart(coin) and isReasonableCoinSize(coin) then part = coin end
    elseif coin:IsA("Model") then
        local best, bestScore = nil, math.huge
        for _, d in ipairs(coin:GetDescendants()) do
            if d:IsA("BasePart") and not isBoardOrGui(d) and not isPlatformPart(d) and isReasonableCoinSize(d) then
                local size = getEffectivePartSize(d) or d.Size
                local maxDim = math.max(size.X, size.Y, size.Z)
                -- Для составной монеты берём основную крупную видимую деталь,
                -- а не крошечный декоративный элемент внутри модели.
                local score = -maxDim
                if d == coin.PrimaryPart then score -= 100 end
                if hasCoinIdentityName(d.Name) or hasCoinTag(d) then score -= 200 end
                if d.Transparency >= 0.98 and not hasCoinIdentityName(d.Name) then score += 100 end
                if d.CanCollide then score += 1 end
                if score < bestScore then
                    bestScore = score
                    best = d
                end
            end
        end
        part = best
    end
    coinPartCache[coin] = part
    return part
end

local function getCoinPosition(coin)
    if not coin then return nil end
    local part = getCoinPart(coin)
    if not part then
        coinLastPos[coin] = nil
        return nil
    end
    -- Для Model используем позицию выбранной детали-монеты, а не Pivot модели:
    -- Pivot нередко находится в центре платформы/контейнера и уводит бота не туда.
    local pos = part.Position
    coinLastPos[coin] = pos
    return pos
end

local function getCoinRouteKey(coin)
    if not coin then return nil end
    local pos = coinLastPos[coin] or getCoinPosition(coin)
    if not pos then return nil end
    local ok, full = pcall(function() return coin:GetFullName() end)
    if not ok or type(full) ~= "string" then full = tostring(coin.Name) end
    return full .. "@" .. aiCellKey(pos)
end

-- Route identity uses signed, quantized X/Y/Z coordinates. Negative and positive
-- coordinates remain distinct; unlike object names, this survives respawns.
highTargetRoute.coinCoordinateKey = function(pos)
    if not pos then return nil end
    return tostring(math.floor(pos.X / 3 + 0.5)) .. "_" ..
        tostring(math.floor(pos.Y / 3 + 0.5)) .. "_" ..
        tostring(math.floor(pos.Z / 3 + 0.5))
end

highTargetRoute.saveCompletedRoute = function(coinPos, elapsed)
    if not aiLearningEnabled or not aiLoaded or not coinPos or not currentWaypoints or #currentWaypoints == 0 then return end
    if type(elapsed) ~= "number" or elapsed <= 0 or elapsed > 600 then return end
    local key = highTargetRoute.coinCoordinateKey(coinPos)
    if not key then return end
    aiMemory.routes = aiMemory.routes or {}
    local list = aiMemory.routes[key] or {}
    local startPos = highTargetRoute.routeStartPosition or lastMovePos
    local route = {time=elapsed, saved=os.time(), start={startPos.X,startPos.Y,startPos.Z}, points={}}
    for i, wp in ipairs(currentWaypoints) do
        if i > 80 then break end
        local v = wp.pos
        route.points[#route.points+1] = {v.X,v.Y,v.Z,wp.jump and 1 or 0}
    end
    if #route.points == 0 then return end
    -- Keep the best 10 by measured collection time; the best 5 are evaluated when replaying.
    table.insert(list, route)
    table.sort(list, function(a,b) return (tonumber(a.time) or math.huge) < (tonumber(b.time) or math.huge) end)
    while #list > 10 do table.remove(list) end
    aiMemory.routes[key] = list
    aiMemory.stats.routeSamples = (aiMemory.stats.routeSamples or 0) + 1
    aiStatus = "маршрут сохранён: " .. tostring(#list) .. "/10, лучшие: " .. tostring(math.min(5,#list)) .. "/5"
    aiSaveMemory(true)
end

highTargetRoute.loadBestStoredRoute = function(coinPos, playerPos)
    if not aiLoaded or not coinPos or not playerPos then return nil end
    local key = highTargetRoute.coinCoordinateKey(coinPos)
    local list = key and aiMemory.routes and aiMemory.routes[key]
    if type(list) ~= "table" then return nil end

    -- Проверяем пять лучших записей. Среди них выбираем вариант с наиболее
    -- выгодным сочетанием измеренного времени и близости стартовой точки.
    local candidates = {}
    for i = 1, math.min(5, #list) do
        local route = list[i]
        local st = route.start
        if type(st) == "table" and #st >= 3 and type(route.points) == "table" and #route.points > 0 then
            local startPos = Vector3.new(tonumber(st[1]) or 0, tonumber(st[2]) or 0, tonumber(st[3]) or 0)
            local startDistance = (startPos - playerPos).Magnitude
            if startDistance <= SEARCH_RADIUS then
                local timeScore = tonumber(route.time) or math.huge
                local score = timeScore + startDistance * 0.35
                candidates[#candidates + 1] = {route=route, startPos=startPos, score=score, distance=startDistance}
            end
        end
    end
    table.sort(candidates, function(a,b) return a.score < b.score end)
    for _, candidate in ipairs(candidates) do
        local out, valid = {}, true
        for _, item in ipairs(candidate.route.points) do
            if type(item) == "table" and #item >= 3 then
                out[#out + 1] = {pos=Vector3.new(tonumber(item[1]) or 0, tonumber(item[2]) or 0, tonumber(item[3]) or 0), jump=(tonumber(item[4]) or 0)==1}
            else
                valid = false
                break
            end
        end
        if valid and #out > 0 then
            aiStatus = (aiLearningEnabled and "обучение: проверяю один из 5 лучших маршрутов (" or "повторяю один из 5 лучших маршрутов (")
                .. string.format("%.1fс, старт %.1f studs)", tonumber(candidate.route.time) or 0, candidate.distance)
            table.insert(out, 1, {pos=candidate.startPos, jump=false})
            return out, candidate.startPos
        end
    end
    return nil, nil
end
-- ===== ХИТБОКС =====
local function destroyCoinAdornment(coin)
    local rec = coinAdornments[coin]
    if rec then
        if rec.adornment and rec.adornment.Parent then pcall(function() rec.adornment:Destroy() end) end
        coinAdornments[coin]=nil
    end
end

local function refreshCoinAdornment(coin)
    if not (hitboxEnabled or tpHitboxEnabled) or destroyed or not coin or not coin.Parent or not isCoinObject(coin) then
        destroyCoinAdornment(coin); return
    end
    local part = getCoinPart(coin)
    if not part then return end
    local isTarget = (coin == currentTarget)
    local rec = coinAdornments[coin]
    if not rec or not rec.adornment or not rec.adornment.Parent or rec.part ~= part then
        destroyCoinAdornment(coin)
        local adorn = Instance.new("BoxHandleAdornment")
        adorn.AlwaysOnTop = true
        adorn.Adornee = part
        adorn.CFrame = CFrame.new()
        adorn.Parent = camera
        rec = {part=part, adornment=adorn}
        coinAdornments[coin]=rec
    end
    local baseSize = part.Size
    if coin:IsA("Model") then
        local ok, ext = pcall(function() return coin:GetExtentsSize() end)
        if ok and ext then baseSize = ext end
    end
    local padScale = tpHitboxEnabled and tpHitboxPaddingScale or hitboxPaddingScale
    rec.adornment.Size = baseSize + (isTarget and TARGET_PADDING or HITBOX_PADDING)*padScale
    rec.adornment.Color3 = isTarget and GREEN_COLOR or RED_COLOR
    rec.adornment.Transparency = isTarget and 0.25 or 0.45
    rec.adornment.AlwaysOnTop = true
end

local function queueCoinHitbox(coin)
    if not hitboxEnabled or hitboxQueued[coin] then return end
    hitboxQueued[coin] = true
    table.insert(hitboxQueue, coin)
end

local function queueAllHitboxes()
    hitboxQueue = {}
    hitboxQueued = {}
    for coin in pairs(coinCache) do
        if coin and coin.Parent and isCoinObject(coin) then
            hitboxQueued[coin] = true
            table.insert(hitboxQueue, coin)
        end
    end
end

local function processHitboxQueue(now)
    if not hitboxEnabled then
        hitboxQueue = {}
        hitboxQueued = {}
        return
    end
    if (now - lastHitboxProcess) < HITBOX_BATCH_INTERVAL then return end
    lastHitboxProcess = now
    local processed = 0
    while #hitboxQueue > 0 and processed < HITBOX_BATCH do
        local coin = table.remove(hitboxQueue, 1)
        hitboxQueued[coin] = nil
        processed += 1
        if coin and coin.Parent and isCoinObject(coin) then
            refreshCoinAdornment(coin)
        else
            destroyCoinAdornment(coin)
        end
    end
end

local function clearAllAdornments()
    for coin in pairs(coinAdornments) do destroyCoinAdornment(coin) end
    hitboxQueue = {}
    hitboxQueued = {}
end

local function setTargetCoin(newTarget)
    local old = currentTarget
    currentTarget = newTarget
    if old ~= newTarget then
        highTargetRoute.targetStartedAt = newTarget and tick() or 0
        highTargetRoute.routeStartPosition = nil
        if newTarget then
            local char = player.Character
            local root = char and char:FindFirstChild("HumanoidRootPart")
            if root then highTargetRoute.routeStartPosition = root.Position end
        end
    end
    if old and old ~= newTarget then refreshCoinAdornment(old) end
    if newTarget then
        refreshCoinAdornment(newTarget)
        local okName, fullName = pcall(function() return newTarget:GetFullName() end)
        warn("[CoinBot] selected target: " .. (okName and tostring(fullName) or tostring(newTarget.Name)))
    end
    if old ~= newTarget then
        highTargetRoute.stationarySince = 0
        highTargetRoute.stationaryLastPos = nil
        highTargetRoute.stationaryTarget = newTarget
        highTargetRoute.routeRepathCount = 0
        highTargetRoute.routeBuildCount = 0
        highTargetRoute.lastRouteBuildDistance = nil
        highTargetRoute.routePenaltyIssued = false
        highTargetRoute.currentRouteIsLearned = false
        highTargetRoute.stationaryStartDistance = nil
        forceRepath = true
        currentWaypoints = {}
        waypointIndex = 1
        stuckJumpCount = 0
        wallRecovery = nil
        wallRecoveryCooldownUntil = 0
        progStartTime = 0
        progStartDist = math.huge
        conveyorJumpModeUntil = 0
        conveyorDistCheckTime = 0
        conveyorDistPrev = math.huge
        highTargetRoute.conveyorLastPosition = nil
        highTargetRoute.conveyorLastSample = 0
        highTargetRoute.conveyorCooldownUntil = 0
        highTargetRoute.conveyorJumpIssued = false
        highTargetRoute.conveyorDetourActive = false
        highTargetRoute.conveyorDetourUntil = 0
        lastVisualWaypoint = -1
        lastVisualTarget = nil
    end
end

-- ===== ПОИСК МОНЕТ =====
local function removeCoin(obj)
    local lastPos = coinLastPos[obj]
    if not lastPos then
        local ok, p = pcall(getCoinPosition, obj)
        if ok then lastPos = p end
    end
    coinLastPos[obj]=nil
    coinKeyCache[obj]=nil
    coinCheckCache[obj]=nil
    coinPartCache[obj]=nil
    hitboxQueued[obj]=nil

    if coinCache[obj] then
        if currentTarget == obj then
            local nearEnough = false
            if lastPos then
                local _, hrp = getCharacterParts()
                if hrp then nearEnough = (hrp.Position - lastPos).Magnitude <= 16 end
            end
            if nearEnough and lastPos then
                highTargetRoute.saveCompletedRoute(lastPos, tick() - (highTargetRoute.targetStartedAt or tick()))
                aiRecord(lastPos, true)
                if aiLearningEnabled then
                    penaltyPoints = math.max(0, penaltyPoints - PENALTY_REWARD_ON_COIN)
                    aiStatus = "награда −1: отлично! монета собрана по заданию"
                    aiMemory.stats = aiMemory.stats or {}
                    aiMemory.stats.penaltyPoints = penaltyPoints
                else
                    aiStatus = "маршрут выполнен: монета собрана без ошибок"
                end
                highTargetRoute.stationarySince = 0
                highTargetRoute.stationaryTarget = nil
                highTargetRoute.stationaryStartDistance = nil
                if aiStorageAvailable then
                    local okEncode, encoded = pcall(function() return HS:JSONEncode(aiMemory) end)
                    if okEncode then pcall(writefile, AI_MEMORY_FILE, encoded) end
                end
            end
            aiSaveMemory(false)
        end
        coinCache[obj]=nil
        stuckCoins[obj]=nil
        destroyCoinAdornment(obj)
        markFilterDirty()
        if currentTarget == obj then setTargetCoin(nil) end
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
        coinCache[obj]=true
        coinLastPos[obj]=nil
        coinKeyCache[obj]=nil
        markFilterDirty()
        if hitboxEnabled then queueCoinHitbox(obj) end
    end
end

local function watchContainer(container)
    if not container or container:GetAttribute("CoinBotWatched") then return end
    container:SetAttribute("CoinBotWatched", true)
    table.insert(connections, container.ChildAdded:Connect(function(child)
        task.defer(function()
            if destroyed or not (isRunning or hitboxEnabled) then return end
            addCoin(child)
        end)
    end))
    table.insert(connections, container.ChildRemoved:Connect(removeCoin))
end

local function cleanCoinCache()
    local toRemove = {}
    for coin in pairs(coinCache) do
        if not coin or not coin.Parent or not isCoinObject(coin) then table.insert(toRemove, coin) end
    end
    for _, coin in ipairs(toRemove) do removeCoin(coin) end
end

local function scanSafe()
    if scanInProgress then return end
    scanInProgress = true
    cleanCoinCache()
    local visited, maxVisited, maxDepth = 0, 900, 2
    local function scanFolder(folder, depth)
        if not folder or depth > maxDepth then return end
        watchContainer(folder)
        for _, ch in ipairs(folder:GetChildren()) do
            visited += 1
            if visited > maxVisited then return end
            if visited % 150 == 0 then task.wait() end
            if ch == player.Character or ch == camera or ch:IsA("Terrain") then continue end
            if isBoardOrGui(ch) then continue end
            if ch:IsA("BasePart") and isPlatformPart(ch) then continue end
            if isCoinObject(ch) then addCoin(ch)
            elseif (ch:IsA("Folder") or ch:IsA("Model")) and depth < maxDepth then
                if ch:IsA("Folder") or #ch:GetChildren() <= 80 then scanFolder(ch, depth+1) end
            end
        end
    end

    for _, name in ipairs(KNOWN_FOLDERS) do
        local f = workspace:FindFirstChild(name)
        if f then scanFolder(f,0) end
        for _, cn in ipairs(CONTAINER_NAMES) do
            local c = workspace:FindFirstChild(cn)
            if c then
                local sub = c:FindFirstChild(name)
                if sub then scanFolder(sub,1) end
            end
        end
    end

    watchContainer(workspace)
    for _, ch in ipairs(workspace:GetChildren()) do
        visited += 1
        if visited > maxVisited then break end
        if visited % 150 == 0 then task.wait() end
        if ch == player.Character or ch == camera or ch:IsA("Terrain") then continue end
        if isBoardOrGui(ch) then continue end
        if ch:IsA("BasePart") and isPlatformPart(ch) then continue end
        if isCoinObject(ch) then addCoin(ch)
        elseif ch:IsA("Folder") or ch:IsA("Model") then scanFolder(ch,1) end
    end

    hasScannedOnce = true
    lastScanTime = tick()
    markFilterDirty()
    if hitboxEnabled then queueAllHitboxes() end
    scanInProgress = false
end

-- Ошибка/удаление объекта во время сканирования не должны оставлять сканер заблокированным.
local function safeScan()
    local ok, err = pcall(scanSafe)
    if not ok then
        scanInProgress = false
        warn("[CoinBot] scan error: " .. tostring(err))
    end
    return ok
end

local function setupCollectionWatchers()
    if initializedWatchers then return end
    initializedWatchers = true
    for _, tag in ipairs({"Coin","SnowflakeCoin","EventCoin","Pickup"}) do
        for _, obj in ipairs(CS:GetTagged(tag)) do addCoin(obj) end
        table.insert(connections, CS:GetInstanceAddedSignal(tag):Connect(function(obj)
            if isRunning or hitboxEnabled then addCoin(obj) end
        end))
        table.insert(connections, CS:GetInstanceRemovedSignal(tag):Connect(removeCoin))
    end
end

local function ensureInitialized()
    if not initializedWatchers then setupCollectionWatchers() end
    if not hasScannedOnce or (tick() - lastScanTime) > RESCAN_INTERVAL then safeScan() end
end

local function getCoinScore(myPos, targetPos)
    local diff = targetPos - myPos
    local distXZ = Vector3.new(diff.X,0,diff.Z).Magnitude
    local dy = diff.Y
    local score = distXZ + math.abs(dy)*1.5
    if dy > MAX_STEP_UP then score += (dy - MAX_STEP_UP)*28.0
    elseif dy > NORMAL_STEP then score += (dy - NORMAL_STEP)*6.0 end
    score += aiCellPenalty(targetPos)*2.0

    -- Когда есть штрафы, сильнее предпочитаем монеты с уже доказанным
    -- быстрым маршрутом: это наиболее надёжный способ быстрее вернуть баллы.
    local routeKey = highTargetRoute.coinCoordinateKey(targetPos)
    local learned = routeKey and aiMemory.routes and aiMemory.routes[routeKey]
    if type(learned) == "table" and #learned > 0 then
        local bestTime = tonumber(learned[1] and learned[1].time) or nil
        if bestTime and bestTime > 0 then
            local confidenceBonus = math.min(22, 12 / math.max(0.5, bestTime / 10))
            local penaltyBoost = 1 + math.min(1.5, math.max(0, penaltyPoints) * 0.08)
            score -= confidenceBonus * penaltyBoost
        end
    end
    return score
end

local function getSortedCoins(force)
    local now = tick()
    if not force and (now - lastSortTime) < 0.4 then return sortedCoinsCache end
    lastSortTime = now
    local _, hrp = getCharacterParts()
    if not hrp then return {} end
    local myPos = hrp.Position
    local list = {}
    for coin in pairs(coinCache) do
        if coin and coin.Parent then
            local skipUntil = stuckCoins[coin]
            local ckey = coinKeyCache[coin] or getCoinRouteKey(coin)
            coinKeyCache[coin] = ckey
            local unreachUntil = ckey and aiMemory.unreachable[ckey] or nil
            if (not skipUntil or now >= skipUntil) and (not unreachUntil or now >= unreachUntil) then
                local pos = getCoinPosition(coin)
                if pos and (myPos - pos).Magnitude <= SEARCH_RADIUS then
                    table.insert(list, {coin=coin, pos=pos, score=getCoinScore(myPos,pos)})
                end
            end
        end
    end
    table.sort(list, function(a,b) return a.score < b.score end)
    sortedCoinsCache = list
    return list
end

-- ===== ВИЗУАЛ ПУТИ =====
local function ensurePathPool()
    if pathFolder and pathFolder.Parent then return end
    pathFolder = Instance.new("Folder")
    pathFolder.Name = "CoinBotPathVisual"
    pathFolder.Parent = workspace
    pathPool = {}
    for i=1, MAX_PATH_PARTS do
        local seg = Instance.new("Part")
        seg.Anchored = true
        seg.CanCollide = false
        seg.CanQuery = false
        seg.CanTouch = false
        seg.Material = Enum.Material.Neon
        seg.Color = GREEN_COLOR
        seg.Transparency = 1
        seg.Size = Vector3.new(0.2,0.2,0.2)
        seg.Parent = pathFolder
        table.insert(pathPool, seg)
    end
    markFilterDirty()
end

local function clearPathVisual()
    if pathPool then
        for _, seg in ipairs(pathPool) do
            if seg and seg.Parent then seg.Transparency = 1 end
        end
    end
end

local function updatePathVisualLive(hrp, targetPos, force)
    if not pathEnabled then clearPathVisual(); return end
    local now = tick()
    local changed = (waypointIndex ~= lastVisualWaypoint) or (currentTarget ~= lastVisualTarget)
    if not force and not changed and (now - lastVisualTime) < 0.25 then return end
    lastVisualTime = now
    lastVisualWaypoint = waypointIndex
    lastVisualTarget = currentTarget

    ensurePathPool()
    if not pathFolder then return end
    for _, seg in ipairs(pathPool) do seg.Transparency = 1 end

    local rawPoints = {hrp.Position}
    for i = waypointIndex, #currentWaypoints do
        table.insert(rawPoints, currentWaypoints[i].pos)
    end
    if targetPos then table.insert(rawPoints, targetPos) end

    local points = {}
    for i=1, #rawPoints do
        local p = rawPoints[i]
        if i == 1 then
            table.insert(points, p + Vector3.new(0,0.35,0))
        else
            local prev = rawPoints[i-1]
            local dist = (p - prev).Magnitude
            local steps = math.max(1, math.ceil(dist / PATH_SUBDIV))
            for s=1, steps do
                local t = s / steps
                local sub = prev:Lerp(p, t)
                table.insert(points, sub + Vector3.new(0,0.35,0))
            end
        end
    end

    local idx = 1
    for i=2, #points do
        if idx > MAX_PATH_PARTS then break end
        local p1, p2 = points[i-1], points[i]
        local dist = (p2 - p1).Magnitude
        if dist > 0.2 then
            local seg = pathPool[idx]
            seg.Size = Vector3.new(0.22, 0.22, dist)
            seg.CFrame = CFrame.lookAt((p1+p2)*0.5, p2)
            seg.Transparency = 0.2
            idx += 1
        end
    end
end

-- ===== A* / PATHFINDING =====
local function getFloorInCell(wx,wz,refY)
    local qx,qz,qy = math.floor(wx/CELL_SIZE), math.floor(wz/CELL_SIZE), math.floor(refY/4)
    local key = qx.."_"..qz.."_"..qy
    local now = tick()
    local cached = floorCache[key]
    if cached and (now - cached.time) < 1.2 then return cached.pos end
    applyRayFilterIfNeeded()
    local origin = Vector3.new(wx, refY+7.0, wz)
    local hit = workspace:Raycast(origin, Vector3.new(0,-14,0), rayParams)
    local res = nil
    if hit and hit.Normal.Y >= 0.55 then
        local fp = hit.Position
        if fp.Y - refY <= MAX_STEP_UP + 0.5 and fp.Y - refY >= -(MAX_DROP+2) then
            local head = workspace:Raycast(fp + Vector3.new(0,2.0,0), Vector3.new(0,3.4,0), rayParams)
            if not head then res = fp end
        end
    end
    floorCache[key] = {pos=res, time=now}
    local c = 0
    for _ in pairs(floorCache) do c += 1 end
    if c > 1500 then floorCache = {} end
    return res
end

local function getObstacleTopY(inst)
    if not inst then return nil end
    local ok, top = pcall(function()
        if inst:IsA("BasePart") then return inst.Position.Y + inst.Size.Y*0.5 end
        if inst:IsA("Model") then
            local cf, size = inst:GetBoundingBox()
            return cf.Position.Y + size.Y*0.5
        end
        local p = inst:FindFirstAncestorWhichIsA("BasePart")
        if p then return p.Position.Y + p.Size.Y*0.5 end
        local m = inst:FindFirstAncestorWhichIsA("Model")
        if m then local cf, size = m:GetBoundingBox(); return cf.Position.Y + size.Y*0.5 end
        return nil
    end)
    return ok and top or nil
end

local function canJumpOverObstacle(fromPos, toPos, dir, hit)
    local topY = getObstacleTopY(hit and hit.Instance)
    if not topY then return false end
    local floorY = fromPos.Y - 3.0
    local h = topY - floorY
    if h < 0.3 or h > MAX_JUMP_OBSTACLE_HEIGHT then return false end
    local side = Vector3.new(-dir.Z,0,dir.X)*0.75
    local elevatedCenterY = fromPos.Y + h + 2.0
    local elevatedStart = CFrame.new(fromPos.X, elevatedCenterY, fromPos.Z)
    local elevatedHit = workspace:Blockcast(elevatedStart, Vector3.new(1.8,1.8,1.8), Vector3.new(toPos.X-fromPos.X,0,toPos.Z-fromPos.Z), rayParams)
    if elevatedHit then return false end
    local landingCenter = toPos + Vector3.new(0,2.0,0)
    local landingHit = workspace:Blockcast(CFrame.new(landingCenter), Vector3.new(1.8,3.8,1.8), Vector3.new(0,0.15,0), rayParams)
    if landingHit then return false end
    for _, off in ipairs({Vector3.zero, side, -side}) do
        local co = fromPos + off + Vector3.new(0, h+3.0, 0)
        if workspace:Raycast(co, Vector3.new(toPos.X-fromPos.X,0,toPos.Z-fromPos.Z), rayParams) then return false end
    end
    return true
end

local function checkStep(fromPos, toPos)
    local diff = toPos - fromPos
    local dy = diff.Y
    if dy > MAX_STEP_UP or dy < -MAX_DROP then return nil end
    local flat = Vector3.new(diff.X,0,diff.Z)
    local distXZ = flat.Magnitude
    if distXZ < 0.2 then return (dy > NORMAL_STEP) and "jump" or "walk" end
    applyRayFilterIfNeeded()
    local dir = flat.Unit
    local side = Vector3.new(-dir.Z,0,dir.X)*1.0
    if dy > NORMAL_STEP then
        local lc = toPos + Vector3.new(0,2.0,0)
        local lh = workspace:Blockcast(CFrame.new(lc), Vector3.new(1.8,3.8,1.8), Vector3.new(0,2.4,0), rayParams)
        if lh then return nil end
        return "jump"
    end
    local cs = CFrame.new(fromPos + Vector3.new(0,2.0,0))
    local bh = workspace:Blockcast(cs, Vector3.new(2.0,3.8,2.0), diff, rayParams)
    if bh then
        if canJumpOverObstacle(fromPos, toPos, dir, bh) then return "jump" end
        return nil
    end
    local heights = {0.65,1.45,2.25,3.05}
    for _, off in ipairs({Vector3.zero, side, -side}) do
        for _, h in ipairs(heights) do
            local a = fromPos + off + Vector3.new(0,h,0)
            local b = toPos + off + Vector3.new(0,h,0)
            local hit = workspace:Raycast(a, b-a, rayParams)
            if hit then
                if canJumpOverObstacle(fromPos, toPos, dir, hit) then return "jump" end
                return nil
            end
        end
    end
    return "walk"
end

local function findPathAStar(startPos, targetPos)
    local sf = getFloorInCell(startPos.X, startPos.Z, startPos.Y+3.0)
    if sf then startPos = Vector3.new(startPos.X, sf.Y, startPos.Z) end
    local dd = targetPos - startPos
    local dXZ = Vector3.new(dd.X,0,dd.Z).Magnitude
    if dXZ < 5.0 then
        local tf = getFloorInCell(targetPos.X, targetPos.Z, startPos.Y+MAX_STEP_UP) or targetPos
        local st = checkStep(startPos, tf)
        if st then
            return {{pos=targetPos, jump=(dd.Y >= -0.9 and (st=="jump" or dd.Y>NORMAL_STEP))}}, true
        end
    end

    local sGX, sGZ = math.floor(startPos.X/CELL_SIZE), math.floor(startPos.Z/CELL_SIZE)
    local gGX, gGZ = math.floor(targetPos.X/CELL_SIZE), math.floor(targetPos.Z/CELL_SIZE)
    local dx, dz = gGX - sGX, gGZ - sGZ
    local distCells = math.max(math.abs(dx), math.abs(dz))
    local stepX, stepZ = 0, 0
    if distCells > WINDOW_RADIUS then
        local len = math.max(math.abs(dx), math.abs(dz), 1)
        stepX = math.floor(dx/len*WINDOW_RADIUS)
        stepZ = math.floor(dz/len*WINDOW_RADIUS)
    else stepX, stepZ = dx, dz end
    local minGX, maxGX = math.min(sGX, sGX+stepX)-3, math.max(sGX, sGX+stepX)+3
    local minGZ, maxGZ = math.min(sGZ, sGZ+stepZ)-3, math.max(sGZ, sGZ+stepZ)+3

    local nodeCache = {}
    local function getNodePos(gx,gz,refY)
        local key = gx.."_"..gz
        if nodeCache[key] ~= nil then return nodeCache[key] end
        local wx, wz = gx*CELL_SIZE + CELL_SIZE*0.5, gz*CELL_SIZE + CELL_SIZE*0.5
        local pos = getFloorInCell(wx, wz, refY)
        nodeCache[key] = pos or false
        return nodeCache[key]
    end
    local sKey, gKey = sGX.."_"..sGZ, gGX.."_"..gGZ
    local goalFloor = getNodePos(gGX,gGZ,targetPos.Y) or targetPos

    local open = {[sKey]={gx=sGX,gz=sGZ,g=0,pos=startPos,f=math.abs(dx)+math.abs(dz),parent=nil}}
    local openList = {sKey}
    local closed = {}
    local bestNodeKey, bestScore, iter = sKey, math.huge, 0
    local dirs = {{1,0,1},{-1,0,1},{0,1,1},{0,-1,1},{1,1,1.414},{1,-1,1.414},{-1,1,1.414},{-1,-1,1.414}}

    while #openList > 0 and iter < MAX_ASTAR_NODES do
        iter += 1
        local bi = 1
        for i=2,#openList do if open[openList[i]].f < open[openList[bi]].f then bi = i end end
        local cKey = table.remove(openList, bi)
        local cur = open[cKey]
        if cur and not closed[cKey] then
            closed[cKey] = true
            local h = (Vector3.new(cur.pos.X,0,cur.pos.Z) - Vector3.new(targetPos.X,0,targetPos.Z)).Magnitude
            local sc = cur.g + h + math.abs(goalFloor.Y - cur.pos.Y)*1.2
            if sc < bestScore then bestScore = sc; bestNodeKey = cKey end
            if cKey == gKey then bestNodeKey = gKey; break end

            for _, d in ipairs(dirs) do
                local nx, nz = cur.gx + d[1], cur.gz + d[2]
                if nx >= minGX and nx <= maxGX and nz >= minGZ and nz <= maxGZ then
                    local nKey = nx.."_"..nz
                    if not closed[nKey] then
                        local nPos = getNodePos(nx,nz,cur.pos.Y)
                        if nPos then
                            local valid = true
                            if d[3] > 1 then
                                local pX = getNodePos(cur.gx+d[1], cur.gz, cur.pos.Y)
                                local pZ = getNodePos(cur.gx, cur.gz+d[2], cur.pos.Y)
                                if not pX or not pZ or not checkStep(cur.pos,pX) or not checkStep(cur.pos,pZ) then valid=false end
                            end
                            if valid then
                                local st = checkStep(cur.pos, nPos)
                                if st then
                                    local cost = d[3] + math.max(0, nPos.Y - cur.pos.Y)*0.8
                                    if st == "jump" then cost += 3.0 end
                                    cost += aiCellPenalty(nPos)
                                    local ng = cur.g + cost
                                    local node = open[nKey]
                                    if not node or ng < node.g then
                                        local heur = math.abs(gGX-nx)+math.abs(gGZ-nz)
                                        open[nKey] = {gx=nx,gz=nz,g=ng,f=ng+heur,parent=cKey,pos=nPos,jumpFromParent=(st=="jump")}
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

    local wps = {}
    local key = bestNodeKey
    local guard = 0
    while key and guard < 120 do
        guard += 1
        local node = open[key]
        if not node then break end
        table.insert(wps, 1, {pos=node.pos, jump=node.jumpFromParent or false})
        key = node.parent
    end
    local reached = (bestNodeKey == gKey)
    if reached then
        local above = targetPos.Y - goalFloor.Y
        if above <= MAX_STEP_UP and above >= -MAX_DROP then
            table.insert(wps, {pos=targetPos, jump=(above>NORMAL_STEP)})
        else
            table.insert(wps, {pos=goalFloor, jump=false})
        end
    end
    return wps, reached
end

local function convertWaypoints(rawWps)
    local out = {}
    for _, wp in ipairs(rawWps) do
        table.insert(out, {pos = wp.Position, jump = (wp.Action == Enum.PathWaypointAction.Jump)})
    end
    return out
end

-- Legacy safe-side detour helper retained for compatibility; conveyor recovery
-- now prefers forward movement with repeated grounded jumps.
highTargetRoute.findConveyorDetour = function(startPos, targetPos, now)
    applyRayFilterIfNeeded()
    highTargetRoute.detourGroundHit = workspace:Raycast(
        startPos + Vector3.new(0, 3, 0), Vector3.new(0, -9, 0), rayParams
    )
    if not highTargetRoute.detourGroundHit then return nil end
    highTargetRoute.detourPart = highTargetRoute.detourGroundHit.Instance
    if not highTargetRoute.detourPart or not highTargetRoute.detourPart:IsA("BasePart") then return nil end
    highTargetRoute.detourLocal = highTargetRoute.detourPart.CFrame:PointToObjectSpace(startPos)
    highTargetRoute.detourHalfX = highTargetRoute.detourPart.Size.X * 0.5
    highTargetRoute.detourHalfZ = highTargetRoute.detourPart.Size.Z * 0.5
    highTargetRoute.detourMargin = 3.5
    highTargetRoute.detourCandidates = {
        Vector3.new(highTargetRoute.detourHalfX + highTargetRoute.detourMargin, 0, highTargetRoute.detourLocal.Z),
        Vector3.new(-highTargetRoute.detourHalfX - highTargetRoute.detourMargin, 0, highTargetRoute.detourLocal.Z),
        Vector3.new(highTargetRoute.detourLocal.X, 0, highTargetRoute.detourHalfZ + highTargetRoute.detourMargin),
        Vector3.new(highTargetRoute.detourLocal.X, 0, -highTargetRoute.detourHalfZ - highTargetRoute.detourMargin),
        Vector3.new(highTargetRoute.detourHalfX + highTargetRoute.detourMargin, 0, highTargetRoute.detourHalfZ + highTargetRoute.detourMargin),
        Vector3.new(-highTargetRoute.detourHalfX - highTargetRoute.detourMargin, 0, highTargetRoute.detourHalfZ + highTargetRoute.detourMargin),
        Vector3.new(highTargetRoute.detourHalfX + highTargetRoute.detourMargin, 0, -highTargetRoute.detourHalfZ - highTargetRoute.detourMargin),
        Vector3.new(-highTargetRoute.detourHalfX - highTargetRoute.detourMargin, 0, -highTargetRoute.detourHalfZ - highTargetRoute.detourMargin),
    }
    highTargetRoute.detourBestPath = nil
    highTargetRoute.detourBestScore = math.huge
    highTargetRoute.detourPathObject = getSharedPath()
    if not highTargetRoute.detourPathObject then return nil end
    for _, localCandidate in ipairs(highTargetRoute.detourCandidates) do
        highTargetRoute.detourWorld = highTargetRoute.detourPart.CFrame:PointToWorldSpace(localCandidate)
        highTargetRoute.detourFloor = workspace:Raycast(
            highTargetRoute.detourWorld + Vector3.new(0, 12, 0), Vector3.new(0, -26, 0), rayParams
        )
        if highTargetRoute.detourFloor and highTargetRoute.detourFloor.Normal.Y >= 0.60 then
            highTargetRoute.detourEndpoint = highTargetRoute.detourFloor.Position + Vector3.new(0, 2.8, 0)
            highTargetRoute.detourHead = workspace:Raycast(
                highTargetRoute.detourEndpoint, Vector3.new(0, 3.2, 0), rayParams
            )
            if not highTargetRoute.detourHead then
                highTargetRoute.detourOK = pcall(function()
                    highTargetRoute.detourPathObject:ComputeAsync(startPos, highTargetRoute.detourEndpoint)
                end)
                if highTargetRoute.detourOK and highTargetRoute.detourPathObject.Status == Enum.PathStatus.Success then
                    highTargetRoute.detourRaw = highTargetRoute.detourPathObject:GetWaypoints()
                    if highTargetRoute.detourRaw and #highTargetRoute.detourRaw > 0 then
                        highTargetRoute.detourScore = (highTargetRoute.detourEndpoint - targetPos).Magnitude
                            + (highTargetRoute.detourEndpoint - startPos).Magnitude * 0.15
                        if highTargetRoute.detourScore < highTargetRoute.detourBestScore then
                            highTargetRoute.detourBestScore = highTargetRoute.detourScore
                            highTargetRoute.detourBestPath = convertWaypoints(highTargetRoute.detourRaw)
                        end
                    end
                end
            end
        end
    end
    return highTargetRoute.detourBestPath
end

local function computeNativePath(startPos, endPos, now)
    if now - lastNativePathTime < NATIVE_PATH_COOLDOWN then return nil end
    local sp = getSharedPath()
    if not sp then return nil end
    lastNativePathTime = now
    local ok = pcall(function() sp:ComputeAsync(startPos, endPos) end)
    if ok and sp.Status == Enum.PathStatus.Success then
        local raw = sp:GetWaypoints()
        if raw and #raw > 0 then return convertWaypoints(raw) end
    end
    return nil
end

-- For a coin well above the player, do not label it unreachable just because
-- its Y difference exceeds jump height. Find a nearby walkable surface at the
-- coin's elevation, then route to that surface instead of trying to jump vertically.
highTargetRoute.findApproachPoints = function(targetPos, startPos)
    applyRayFilterIfNeeded()
    local candidates = {}
    local seen = {}

    for _, radius in ipairs(highTargetRoute.radii) do
        for i = 0, highTargetRoute.angles - 1 do
            local angle = (math.pi * 2 * i) / highTargetRoute.angles
            local x = targetPos.X + math.cos(angle) * radius
            local z = targetPos.Z + math.sin(angle) * radius
            local key = math.floor(x / 2) .. "_" .. math.floor(z / 2)
            if not seen[key] then
                seen[key] = true
                local origin = Vector3.new(x, targetPos.Y + 10, z)
                local hit = workspace:Raycast(origin, Vector3.new(0, -34, 0), rayParams)
                if hit and hit.Normal.Y >= 0.60 then
                    local floorPos = hit.Position
                    local heightDelta = targetPos.Y - floorPos.Y
                    if heightDelta >= -2.0 and heightDelta <= 3.5 then
                        local headOrigin = floorPos + Vector3.new(0, 2.1, 0)
                        local headBlocked = workspace:Raycast(headOrigin, Vector3.new(0, 3.2, 0), rayParams)
                        if not headBlocked then
                            local approach = floorPos + Vector3.new(0, 2.8, 0)
                            local flatDistance = Vector3.new(
                                approach.X - startPos.X, 0, approach.Z - startPos.Z
                            ).Magnitude
                            table.insert(candidates, {pos = approach, distance = flatDistance})
                        end
                    end
                end
            end
        end
    end

    table.sort(candidates, function(a, b) return a.distance < b.distance end)
    return candidates
end

highTargetRoute.compute = function(startPos, targetPos, now)
    local sp = getSharedPath()
    if not sp then return nil end

    -- First try a native path to the coin itself; if the coin floats above a
    -- platform or is not a valid navmesh endpoint, try walkable surfaces around it.
    local points = highTargetRoute.findApproachPoints(targetPos, startPos)
    for i = 1, math.min(#points, 5) do
        local endpoint = points[i].pos
        local ok = pcall(function() sp:ComputeAsync(startPos, endpoint) end)
        if ok and sp.Status == Enum.PathStatus.Success then
            local raw = sp:GetWaypoints()
            if raw and #raw > 0 then
                lastNativePathTime = now
                return convertWaypoints(raw), endpoint
            end
        end
    end
    return nil
end

-- ===== ПРЫЖКИ =====
-- Прыжок через единый безопасный шлюз: никакие аварийные вызовы не обходят
-- cooldown, а штатная сила прыжка игры не перезаписывается.
local function doJump(hum, now, force, jumpReason)
    if not hum or not hum.Parent or hum.Health <= 0 then return false end
    if hum.FloorMaterial == Enum.Material.Air then return false end

    -- Все причины прыжка проходят общий cooldown. force сохраняется для
    -- совместимости вызовов, но не позволяет обходить физическое состояние.
    if (now - lastJumpTime) < JUMP_COOLDOWN then return false end

    local stateOK, state = pcall(function() return hum:GetState() end)
    if stateOK and (state == Enum.HumanoidStateType.Jumping
        or state == Enum.HumanoidStateType.Freefall
        or state == Enum.HumanoidStateType.FallingDown) then
        return false
    end

    -- Оцениваем только реально выданные команды прыжка. Попытки, заблокированные
    -- cooldown/состоянием персонажа, штраф не создают.
    local validReasons = {
        obstacle=true, conveyor=true, height=true, recovery=true
    }
    local justified = validReasons[jumpReason] == true
    local tooFrequent = not justified
        and (now - (highTargetRoute.lastScoredJumpAt or 0)) < 1.65

    lastJumpTime = now
    local jumpOK = pcall(function()
        hum.Jump = true
        hum:ChangeState(Enum.HumanoidStateType.Jumping)
    end)
    if jumpOK then
        highTargetRoute.lastScoredJumpAt = now
        if aiLearningEnabled then
            if justified then
                penaltyPoints = math.max(0, penaltyPoints - 1)
                aiStatus = "похвала: правильный прыжок, награда −1"
            elseif tooFrequent then
                penaltyPoints += 1
                aiStatus = "выговор: частые прыжки без препятствия, штраф +1"
            end
            aiMemory.stats = aiMemory.stats or {}
            aiMemory.stats.penaltyPoints = penaltyPoints
            if aiStorageAvailable then
                local okEncode, encoded = pcall(function() return HS:JSONEncode(aiMemory) end)
                if okEncode then pcall(writefile, AI_MEMORY_FILE, encoded) end
            end
        end
    end
    return jumpOK
end

local function checkObstacleJumpAhead(hum, hrp, flatDir, now, routeTarget)
    if not flatDir or flatDir.Magnitude < 0.1 then return false end
    if hum.FloorMaterial == Enum.Material.Air then return false end
    if (now - lastJumpTime) < JUMP_COOLDOWN or (now - lastObstacleJumpCheck) < 0.18 then return false end
    lastObstacleJumpCheck = now
    applyRayFilterIfNeeded()
    local dir = flatDir.Unit
    local heights = {-1.8, -0.8, 0.2, 1.2, 2.2}
    local hit = nil
    for _, h in ipairs(heights) do
        local origin = hrp.Position + Vector3.new(0, h, 0)
        local r = workspace:Raycast(origin, dir * 3.8, rayParams)
        if r then hit = r; break end
    end
    if not hit then return false end
    local topY = getObstacleTopY(hit.Instance)
    if not topY then return false end
    local floorY = hrp.Position.Y - 3.0
    local hFromFloor = topY - floorY
    if hFromFloor < 0.6 or hFromFloor > MAX_JUMP_OBSTACLE_HEIGHT then return false end
    local headroom = workspace:Raycast(hit.Position + Vector3.new(0,2,0), Vector3.new(0,4.5,0), rayParams)
    if headroom then return false end
    local landingXZ = hrp.Position + dir * 4.2
    local landingHit = workspace:Raycast(Vector3.new(landingXZ.X, hrp.Position.Y+6, landingXZ.Z), Vector3.new(0,-14,0), rayParams)
    if not landingHit or landingHit.Normal.Y < 0.55 then return false end

    -- A wall is only treated as jumpable after the existing height/headroom/
    -- landing checks pass. First create room behind the player, then jump forward.
    if beginWallRecovery and routeTarget then
        if beginWallRecovery(hum, hrp, routeTarget, now, false) then
            return true
        end
    end
    return doJump(hum, now, true, "obstacle")
end

-- ===== ШТРАФНАЯ СИСТЕМА =====
-- Начисляем 1 штрафной балл за каждые 3 секунды реального простоя
-- при активной цели. Небольшое движение не считается простоем.
local function updateStationaryPenalty(hrp, targetPos, now)
    if not aiLearningEnabled then
        highTargetRoute.stationarySince = 0
        highTargetRoute.stationaryTarget = nil
        highTargetRoute.stationaryStartDistance = nil
        return
    end
    -- Нет доступных монет — нет задания и нет основания штрафовать за простой.
    -- Учитываем только реальные монеты в радиусе поиска, не находящиеся
    -- во временном cooldown и не помеченные как недоступные.
    local availableCoinExists = false
    if hrp then
        for coin in pairs(coinCache) do
            if coin and coin.Parent then
                local pos = getCoinPosition(coin)
                if pos and (pos - hrp.Position).Magnitude <= SEARCH_RADIUS then
                    local skipUntil = stuckCoins[coin]
                    local ckey = coinKeyCache[coin] or getCoinRouteKey(coin)
                    coinKeyCache[coin] = ckey
                    local unreachUntil = ckey and aiMemory.unreachable[ckey] or nil
                    if (not skipUntil or now >= skipUntil) and (not unreachUntil or now >= unreachUntil) then
                        availableCoinExists = true
                        break
                    end
                end
            end
        end
    end
    if not availableCoinExists then
        highTargetRoute.stationarySince = 0
        highTargetRoute.stationaryLastPos = hrp and hrp.Position or nil
        highTargetRoute.stationaryTarget = nil
        highTargetRoute.stationaryStartDistance = nil
        return
    end

    if not hrp or not currentTarget or not currentTarget.Parent or not targetPos then
        highTargetRoute.stationarySince = 0
        highTargetRoute.stationaryLastPos = hrp and hrp.Position or nil
        highTargetRoute.stationaryTarget = nil
        highTargetRoute.stationaryStartDistance = nil
        return
    end

    if highTargetRoute.stationaryTarget ~= currentTarget or not targetPos then
        highTargetRoute.stationaryTarget = currentTarget
        highTargetRoute.stationarySince = now
        highTargetRoute.stationaryLastPos = hrp.Position
        highTargetRoute.stationaryStartDistance = targetPos and (Vector3.new(targetPos.X,0,targetPos.Z) - Vector3.new(hrp.Position.X,0,hrp.Position.Z)).Magnitude or nil
        return
    end

    -- Считаем прогресс к монете, а не любое движение персонажа:
    -- прыжок на месте и отталкивание конвейером не должны сбрасывать штрафной таймер.
    local currentDistance = (Vector3.new(targetPos.X,0,targetPos.Z) - Vector3.new(hrp.Position.X,0,hrp.Position.Z)).Magnitude
    local startDistance = highTargetRoute.stationaryStartDistance
    if startDistance == nil then
        highTargetRoute.stationaryStartDistance = currentDistance
        highTargetRoute.stationarySince = now
        return
    end
    if currentDistance <= startDistance - PENALTY_MIN_MOVEMENT then
        highTargetRoute.stationarySince = now
        highTargetRoute.stationaryStartDistance = currentDistance
        return
    end

    if highTargetRoute.stationarySince == 0 then
        highTargetRoute.stationarySince = now
        return
    end

    if (now - highTargetRoute.stationarySince) >= PENALTY_STATIONARY_SECONDS
        and (now - (highTargetRoute.lastPenaltyAt or 0)) >= PENALTY_STATIONARY_SECONDS then
        penaltyPoints += PENALTY_STATIONARY_AMOUNT
        aiMemory.stats = aiMemory.stats or {}
        aiMemory.stats.penaltyPoints = penaltyPoints
        highTargetRoute.lastPenaltyAt = now
        highTargetRoute.stationarySince = now
        highTargetRoute.stationaryStartDistance = currentDistance
        aiStatus = "выговор: нет приближения к монете 3 секунды, штраф +5"
        -- Save the score when storage is available; AI cell learning is not required
        -- for the penalty counter to work during the current session.
        if aiStorageAvailable then
            local okEncode, encoded = pcall(function() return HS:JSONEncode(aiMemory) end)
            if okEncode then pcall(writefile, AI_MEMORY_FILE, encoded) end
        end
    end
end

-- ===== ДВИЖЕНИЕ =====
local function resetMovement()
    highTargetRoute.stationarySince = 0
    highTargetRoute.stationaryLastPos = nil
    highTargetRoute.stationaryTarget = nil
    highTargetRoute.stationaryStartDistance = nil
    highTargetRoute.currentRouteIsLearned = false
    currentWaypoints = {}
    waypointIndex = 1
    forceRepath = true
    lastMoveCheckTime = 0
    stuckJumpCount = 0
    wallRecovery = nil
    wallRecoveryCooldownUntil = 0
    progStartTime = 0
    progStartDist = math.huge
    conveyorJumpModeUntil = 0
    conveyorDistCheckTime = 0
    conveyorDistPrev = math.huge
    highTargetRoute.conveyorLastPosition = nil
    highTargetRoute.conveyorLastSample = 0
    highTargetRoute.conveyorJumpIssued = false
    highTargetRoute.conveyorDetourActive = false
    highTargetRoute.conveyorDetourUntil = 0
    lastVisualWaypoint = -1
    local hum = getCharacterParts()
    if hum then
        pcall(function() hum:Move(Vector3.zero,false) end)
        if baseWalkSpeed then pcall(function() hum.WalkSpeed = baseWalkSpeed end) end
    end
end

local function stopHumanoid()
    local hum, hrp = getCharacterParts()
    if hum then
        pcall(function()
            if hrp then hum:MoveTo(hrp.Position) end
            hum:Move(Vector3.zero,false)
            if baseWalkSpeed then hum.WalkSpeed = baseWalkSpeed end
        end)
    end
    lastMoveToPos = nil
    lastMoveToTime = 0
end

local function issueMoveTo(hum, dest, now, force)
    if force or not lastMoveToPos or (dest - lastMoveToPos).Magnitude >= 1.5 or (now - lastMoveToTime) >= 1.2 then
        hum:MoveTo(dest)
        lastMoveToPos = dest
        lastMoveToTime = now
    end
end

beginWallRecovery = function(hum, hrp, routeTarget, now, countAsStuckAttempt)
    if wallRecovery or now < wallRecoveryCooldownUntil then return false end
    if hum.FloorMaterial == Enum.Material.Air then return false end
    if typeof(routeTarget) ~= "Vector3" then return false end

    local flatToRoute = Vector3.new(routeTarget.X - hrp.Position.X, 0, routeTarget.Z - hrp.Position.Z)
    if flatToRoute.Magnitude < 0.1 then return false end
    local direction = flatToRoute.Unit

    -- Use a body-sized backward cast to avoid ordering a full retreat into another wall.
    applyRayFilterIfNeeded()
    local retreatDistance = WALL_BACKSTEP_STUDS
    local castOK, backHit = pcall(function()
        return workspace:Blockcast(
            CFrame.new(hrp.Position + Vector3.new(0, 1.5, 0)),
            Vector3.new(1.8, 3.0, 1.8),
            -direction * WALL_BACKSTEP_STUDS,
            rayParams
        )
    end)
    if castOK and backHit then
        retreatDistance = math.max(0, math.min(WALL_BACKSTEP_STUDS, backHit.Distance - 0.45))
    end
    if retreatDistance < 0.8 then return false end

    local retreatPosition = hrp.Position - direction * retreatDistance
    wallRecovery = {
        phase = "retreat",
        target = currentTarget,
        routeTarget = routeTarget,
        direction = direction,
        retreatPosition = retreatPosition,
        startPosition = hrp.Position,
        startedAt = now,
        phaseStartedAt = now,
        countAsStuckAttempt = countAsStuckAttempt and true or false,
    }
    lastMoveToPos = nil
    lastObstacleJumpCheck = now
    aiStatus = "стена: шаг назад " .. string.format("%.1f", retreatDistance) .. " studs"
    issueMoveTo(hum, retreatPosition, now, true)
    return true
end

local function markUnreachable(coin, targetPos, hrpPos)
    if not coin then return end
    local ckey = coinKeyCache[coin] or getCoinRouteKey(coin)
    local dy = targetPos.Y - hrpPos.Y
    local now = tick()

    -- Высота в пределах диапазона прыжка не доказывает, что монета недоступна:
    -- возможно, между игроком и монетой стена или неверно выбранный обход.
    if dy > highTargetRoute.maxY then
        -- If the elevated-route planner has already failed, suppress this coin
        -- for the full cooldown. A short cooldown caused repeated target ping-pong.
        stuckCoins[coin] = now + FAILED_COIN_COOLDOWN
        aiStatus = "высокая цель: обход не найден, временно пропускаю"
    elseif dy >= -JUMP_REACHABLE_DOWN and dy <= JUMP_REACHABLE_UP then
        stuckCoins[coin] = now + FAILED_COIN_COOLDOWN
        aiStatus = "временный пропуск: маршрут заблокирован"
    else
        if ckey and aiLoaded then aiMemory.unreachable[ckey] = now + 60 end
        stuckCoins[coin] = now + FAILED_COIN_COOLDOWN
        aiStatus = "монета недоступна по Y"
    end

    aiRecord(targetPos, false)
    aiSaveMemory(false)
end

local function processMovement()
    if not aiLoaded then ensureAILoaded() end
    local hum, hrp = getCharacterParts()
    if not hum or not hrp or hum.Health <= 0 then return end
    if not baseWalkSpeed then baseWalkSpeed = hum.WalkSpeed > 0 and hum.WalkSpeed or 16 end
    hum.AutoRotate = true
    if hum.Sit then pcall(function() hum.Sit = false end) end
    if hrp.Anchored then pcall(function() hrp.Anchored = false end) end
    local now = tick()

    if currentTarget and (not currentTarget.Parent or not isCoinObject(currentTarget)) then setTargetCoin(nil) end
    if not currentTarget then
        local sorted = getSortedCoins(false)
        if #sorted == 0 then
            setTargetCoin(nil)
            clearPathVisual()
            return
        end
        setTargetCoin(sorted[1].coin)
    end

    local targetPos = getCoinPosition(currentTarget)
    if not targetPos then setTargetCoin(nil); return end

    -- Give each coin a maximum of 40 seconds. If it is still present and has
    -- not been collected, temporarily skip it and let the selector choose another.
    if highTargetRoute.targetStartedAt == 0 then highTargetRoute.targetStartedAt = now end
    if (now - highTargetRoute.targetStartedAt) >= highTargetRoute.targetTimeout then
        if aiLearningEnabled then
            penaltyPoints += PENALTY_TIMEOUT_AMOUNT
            aiMemory.stats = aiMemory.stats or {}
            aiMemory.stats.penaltyPoints = penaltyPoints
            aiStatus = "выговор: монета не собрана за 40 секунд, штраф +2"
            if aiStorageAvailable then
                local okEncode, encoded = pcall(function() return HS:JSONEncode(aiMemory) end)
                if okEncode then pcall(writefile, AI_MEMORY_FILE, encoded) end
            end
        else
            aiStatus = "лимит 40 секунд: переключаюсь на другую монету"
        end
        stuckCoins[currentTarget] = now + FAILED_COIN_COOLDOWN
        setTargetCoin(nil)
        resetMovement()
        clearPathVisual()
        return
    end

    local diffTarget = targetPos - hrp.Position
    local dist3DTarget = diffTarget.Magnitude
    local flatToTarget = Vector3.new(diffTarget.X, 0, diffTarget.Z)
    local studsToTarget = flatToTarget.Magnitude

    -- Finish an active wall maneuver before issuing ordinary route commands.
    if wallRecovery then
        if wallRecovery.target ~= currentTarget or not currentTarget or not currentTarget.Parent then
            wallRecovery = nil
            wallRecoveryCooldownUntil = now + WALL_RECOVERY_COOLDOWN
        elseif wallRecovery.phase == "retreat" then
            issueMoveTo(hum, wallRecovery.retreatPosition, now, false)
            local retreatDelta = Vector3.new(
                hrp.Position.X - wallRecovery.retreatPosition.X,
                0,
                hrp.Position.Z - wallRecovery.retreatPosition.Z
            )
            local backMoved = (hrp.Position - wallRecovery.startPosition):Dot(-wallRecovery.direction)
            if retreatDelta.Magnitude <= 0.9 then
                wallRecovery.phase = "jump"
                wallRecovery.phaseStartedAt = now
                lastMoveToPos = nil
                aiStatus = "стена: прыжок вперёд по маршруту"
            elseif (now - wallRecovery.startedAt) >= WALL_BACKSTEP_TIMEOUT then
                if backMoved >= 1.0 then
                    wallRecovery.phase = "jump"
                    wallRecovery.phaseStartedAt = now
                    lastMoveToPos = nil
                    aiStatus = "стена: короткий отход, прыжок по маршруту"
                else
                    -- The retreat was blocked; do not jump from the same stuck
                    -- position. Cancel this maneuver and ask the pathfinder again.
                    wallRecovery = nil
                    wallRecoveryCooldownUntil = now + WALL_RECOVERY_COOLDOWN
                    forceRepath = true
                    currentWaypoints = {}
                    waypointIndex = 1
                    lastMoveToPos = nil
                    aiStatus = "отход заблокирован: перестраиваю маршрут"
                    updatePathVisualLive(hrp, targetPos, false)
                    return
                end
            else
                updatePathVisualLive(hrp, targetPos, false)
                return
            end
        end

        if wallRecovery and wallRecovery.phase == "jump" then
            -- Keep the jump phase active until physics confirms take-off.
            -- A successful pcall only means the command was accepted, not that
            -- the character actually left the ground.
            issueMoveTo(hum, wallRecovery.routeTarget, now, false)
            local jumpConfirmed = false
            local stateOK, jumpState = pcall(function() return hum:GetState() end)
            local velocityY = hrp.AssemblyLinearVelocity.Y
            if (stateOK and (jumpState == Enum.HumanoidStateType.Jumping
                or jumpState == Enum.HumanoidStateType.Freefall)) or velocityY > 2.0 then
                jumpConfirmed = true
            elseif hum.FloorMaterial ~= Enum.Material.Air then
                doJump(hum, now, true, "recovery")
            end

            if jumpConfirmed then
                if wallRecovery.countAsStuckAttempt then
                    stuckJumpCount += 1
                    aiStatus = "стена: отход + подтверждённый прыжок " .. stuckJumpCount .. "/" .. MAX_STUCK_JUMPS
                else
                    aiStatus = "стена: отход + подтверждённый прыжок по маршруту"
                end
                wallRecovery = nil
                wallRecoveryCooldownUntil = now + WALL_RECOVERY_COOLDOWN
                progStartTime = now
                progStartDist = studsToTarget

                if stuckJumpCount >= MAX_STUCK_JUMPS then
                    markUnreachable(currentTarget, targetPos, hrp.Position)
                    setTargetCoin(nil)
                    resetMovement()
                    clearPathVisual()
                    return
                end
            elseif (now - wallRecovery.phaseStartedAt) >= WALL_JUMP_TIMEOUT then
                wallRecovery = nil
                wallRecoveryCooldownUntil = now + WALL_RECOVERY_COOLDOWN
                progStartTime = now
                progStartDist = studsToTarget
                forceRepath = true
                currentWaypoints = {}
                waypointIndex = 1
                lastMoveToPos = nil
                aiStatus = "прыжок не подтверждён: ищу другой маршрут"
            else
                aiStatus = "стена: выполняю прыжок после отхода"
            end
            updatePathVisualLive(hrp, targetPos, false)
            return
        end
    end

    -- Measure progress along the active route, not straight-line distance to
    -- the coin. A valid staircase often moves sideways/backward before rising,
    -- so coin-distance can temporarily increase while the bot is progressing.
    highTargetRoute.progressWaypoint = currentWaypoints[waypointIndex]
    highTargetRoute.progressDistance = highTargetRoute.progressWaypoint
        and (hrp.Position - highTargetRoute.progressWaypoint.pos).Magnitude or studsToTarget
    if progStartTime == 0 then
        progStartTime = now
        progStartDist = highTargetRoute.progressDistance
        highTargetRoute.progressWaypointIndex = waypointIndex
    end

    -- Detect the belt by comparing the direction the bot is trying to move
    -- with the character's real displacement. This also catches side/back push,
    -- not only a large increase in distance to the coin.
    if conveyorDistCheckTime == 0 then
        conveyorDistCheckTime = now
        conveyorDistPrev = studsToTarget
        highTargetRoute.conveyorLastPosition = hrp.Position
        highTargetRoute.conveyorLastSample = now
    elseif (now - conveyorDistCheckTime) >= 0.65 then
        highTargetRoute.conveyorDisplacement = highTargetRoute.conveyorLastPosition
            and (hrp.Position - highTargetRoute.conveyorLastPosition) or Vector3.zero
        highTargetRoute.conveyorToward = flatToTarget.Magnitude > 0.1 and flatToTarget.Unit or Vector3.zero
        highTargetRoute.conveyorActualForward = Vector3.new(
            highTargetRoute.conveyorDisplacement.X, 0, highTargetRoute.conveyorDisplacement.Z
        ):Dot(highTargetRoute.conveyorToward)
        highTargetRoute.conveyorWantedForward = Vector3.new(
            hum.MoveDirection.X, 0, hum.MoveDirection.Z
        ):Dot(highTargetRoute.conveyorToward)

        if now >= highTargetRoute.conveyorCooldownUntil
            and studsToTarget > 6
            and (studsToTarget >= conveyorDistPrev + CONVEYOR_INCREASE_STUDS
                or (highTargetRoute.conveyorWantedForward > 0.25 and highTargetRoute.conveyorActualForward < -0.35)
                or (highTargetRoute.conveyorWantedForward > 0.55 and highTargetRoute.conveyorActualForward < 0.25)) then
            -- The belt is pushing against the requested direction. Stay on the
            -- current route and use repeated, cooldown-limited jumps while
            -- continuing to MoveTo the next route point. Do not divert sideways.
            highTargetRoute.conveyorCooldownUntil = now + 0.35
            highTargetRoute.conveyorJumpIssued = false
            highTargetRoute.conveyorDetourActive = false
            conveyorJumpModeUntil = now + 1.55
            aiStatus = "конвейер толкает: двигаюсь вперёд прыжками"
        end
        conveyorDistPrev = studsToTarget
        conveyorDistCheckTime = now
        highTargetRoute.conveyorLastPosition = hrp.Position
        highTargetRoute.conveyorLastSample = now
    end

    if highTargetRoute.conveyorDetourActive then
        if now >= highTargetRoute.conveyorDetourUntil then
            highTargetRoute.conveyorDetourActive = false
            currentWaypoints = {}
            waypointIndex = 1
            forceRepath = true
            conveyorJumpModeUntil = now + 1.15
            aiStatus = "конвейер: обход не завершён, пробую прыжок"
        elseif (currentWaypoints[waypointIndex] == nil) then
            highTargetRoute.conveyorDetourActive = false
            forceRepath = true
            aiStatus = "конвейер обойдён: возвращаюсь к цели"
        end
    end

    if now < conveyorJumpModeUntil then
        -- Keep moving toward the current waypoint and request another jump
        -- whenever the character has landed. doJump enforces the shared
        -- cooldown and refuses requests while airborne.
        if hum.FloorMaterial ~= Enum.Material.Air then
            if doJump(hum, now, true, "conveyor") then
                highTargetRoute.conveyorJumpIssued = true
            end
        else
            highTargetRoute.conveyorJumpIssued = false
        end
        -- На конвейере не преследуем старую waypoint-точку: дорожка может
        -- снести персонажа в сторону/назад, и waypoint окажется за спиной.
        -- Каждый цикл заново берём актуальную позицию монеты как цель.
        highTargetRoute.conveyorRouteAim = targetPos
        highTargetRoute.conveyorRouteDelta = Vector3.new(
            highTargetRoute.conveyorRouteAim.X - hrp.Position.X, 0,
            highTargetRoute.conveyorRouteAim.Z - hrp.Position.Z
        )
        if highTargetRoute.conveyorRouteDelta.Magnitude > 0.5 then
            highTargetRoute.conveyorStepPos = hrp.Position
                + highTargetRoute.conveyorRouteDelta.Unit * math.min(4, highTargetRoute.conveyorRouteDelta.Magnitude)
            highTargetRoute.conveyorStepPos = Vector3.new(
                highTargetRoute.conveyorStepPos.X, hrp.Position.Y, highTargetRoute.conveyorStepPos.Z
            )
            issueMoveTo(hum, highTargetRoute.conveyorStepPos, now, true)
        end
        updatePathVisualLive(hrp, targetPos, false)
        return
    elseif conveyorJumpModeUntil ~= 0 then
        conveyorJumpModeUntil = 0
        highTargetRoute.conveyorJumpIssued = false
        forceRepath = true
        currentWaypoints = {}
        waypointIndex = 1
        lastMoveToPos = nil
        aiStatus = "конвейер пройден: перестраиваю маршрут"
    end

    if (now - progStartTime) >= PROGRESS_WINDOW then
        highTargetRoute.progressWaypoint = currentWaypoints[waypointIndex]
        highTargetRoute.progressDistance = highTargetRoute.progressWaypoint
            and (hrp.Position - highTargetRoute.progressWaypoint.pos).Magnitude or studsToTarget
        highTargetRoute.waypointAdvanced = highTargetRoute.progressWaypointIndex ~= waypointIndex
        highTargetRoute.progressAmount = highTargetRoute.waypointAdvanced
            and math.huge or (progStartDist - highTargetRoute.progressDistance)
        if highTargetRoute.progressAmount < 1.0 then
            -- Почти полное отсутствие движения: отойти назад, затем прыгнуть.
            -- Если игрок продвинулся хотя бы на 1 stud, продолжаем идти без паузы:
            -- медленный, но реальный прогресс не должен запускать recovery.
            -- вперёд к текущей точке пути. Порог 5 studs / окно 1.5 сек не меняются.
            local routeWp = currentWaypoints[waypointIndex]
            local routeAim = (routeWp and routeWp.pos) or targetPos
            if beginWallRecovery and beginWallRecovery(hum, hrp, routeAim, now, true) then
                return
            end

            -- Если отступить физически некуда, сохраняем прежний запасной прыжок.
            local jumped = doJump(hum, now, true, "recovery")
            if jumped then
                stuckJumpCount += 1
                aiStatus = "нет прогресса: прыжок "..stuckJumpCount.."/"..MAX_STUCK_JUMPS
            end

            if stuckJumpCount >= MAX_STUCK_JUMPS then
                markUnreachable(currentTarget, targetPos, hrp.Position)
                setTargetCoin(nil)
                resetMovement()
                clearPathVisual()
                return
            end

            forceRepath = true
            currentWaypoints = {}
            waypointIndex = 1
        else
            stuckJumpCount = 0
            aiStatus = "движение по маршруту"
        end
        progStartTime = now
        highTargetRoute.progressWaypoint = currentWaypoints[waypointIndex]
        progStartDist = highTargetRoute.progressWaypoint
            and (hrp.Position - highTargetRoute.progressWaypoint.pos).Magnitude or studsToTarget
        highTargetRoute.progressWaypointIndex = waypointIndex
    end

    if lastMoveCheckTime == 0 then
        lastMovePos = hrp.Position
        lastMoveCheckTime = now
        highTargetRoute.stationaryLastPos = hrp.Position
        highTargetRoute.stationarySince = now
        highTargetRoute.stationaryTarget = currentTarget
        highTargetRoute.stationaryStartDistance = studsToTarget
    elseif (now - lastMoveCheckTime) >= 0.25 then
        updateStationaryPenalty(hrp, targetPos, now)
        local moved = (hrp.Position - lastMovePos).Magnitude
        if moved > 18 then
            forceRepath = true
            stuckJumpCount = 0
        end
        lastMoveCheckTime = now
        lastMovePos = hrp.Position
    end

    -- Never bypass an active waypoint route with a direct MoveTo to the coin.
    -- Near a wall/staircase this shortcut caused left-right oscillation between
    -- the blocked straight line and the valid stair route. Final approach is
    -- handled by the last waypoint and the normal coin pickup radius.

    local needRepath = forceRepath or #currentWaypoints == 0 or waypointIndex > #currentWaypoints
    if needRepath and (now - lastRepathTime) >= REPATH_COOLDOWN then
        forceRepath = false
        lastRepathTime = now
        local path, reached
        -- Reuse learned routes from the five best records, even when active
        -- AI training is disabled. First navigate to the chosen route's start.
        local storedRoute, storedStart = highTargetRoute.loadBestStoredRoute(targetPos, hrp.Position)
        if storedRoute and storedStart then
            local approach = nil
            if (storedStart - hrp.Position).Magnitude > 3.5 then
                approach = computeNativePath(hrp.Position, storedStart, now)
                if not approach or #approach == 0 then
                    approach = select(1, findPathAStar(hrp.Position, storedStart))
                end
            end
            if (storedStart - hrp.Position).Magnitude <= 3.5 then
                path = storedRoute
            elseif approach and #approach > 0 then
                for _, routeWp in ipairs(storedRoute) do
                    approach[#approach + 1] = routeWp
                end
                path = approach
            else
                -- If no safe approach to the learned route's start exists,
                -- discard the replay and calculate a fresh route to the coin.
                path = nil
            end
            reached = path ~= nil
            highTargetRoute.currentRouteIsLearned = path ~= nil
        else
            highTargetRoute.currentRouteIsLearned = false
        end
        if aiLearningEnabled and (highTargetRoute.routeBuildCount or 0) > 0 then
            local previousDistance = highTargetRoute.lastRouteBuildDistance
            if previousDistance and studsToTarget >= previousDistance - 1.5 then
                highTargetRoute.routeRepathCount = (highTargetRoute.routeRepathCount or 0) + 1
            else
                highTargetRoute.routeRepathCount = 0
                highTargetRoute.routePenaltyIssued = false
            end
            if highTargetRoute.routeRepathCount > PENALTY_ROUTE_SWITCH_LIMIT and not highTargetRoute.routePenaltyIssued then
                penaltyPoints += PENALTY_ROUTE_SWITCH_AMOUNT
                highTargetRoute.routePenaltyIssued = true
                aiMemory.stats = aiMemory.stats or {}
                aiMemory.stats.penaltyPoints = penaltyPoints
                aiStatus = "выговор: более 3 безрезультатных смен маршрута, штраф +1"
                if aiStorageAvailable then
                    local okEncode, encoded = pcall(function() return HS:JSONEncode(aiMemory) end)
                    if okEncode then pcall(writefile, AI_MEMORY_FILE, encoded) end
                end
            end
        end
        local directDistance = (Vector3.new(targetPos.X,0,targetPos.Z) - Vector3.new(hrp.Position.X,0,hrp.Position.Z)).Magnitude
        local targetHeight = targetPos.Y - hrp.Position.Y

        if targetHeight > highTargetRoute.maxY and not path then
            -- Elevated target: ONLY accept a verified route to a walkable
            -- approach surface. Never fall through to direct native/A* routing
            -- to the coin itself: that caused the bot to alternate between
            -- attempting the high coin and abandoning it on every repath.
            local highPath = highTargetRoute.compute(hrp.Position, targetPos, now)
            if highPath and #highPath > 0 then
                path = highPath
                reached = true
                aiStatus = "высокая цель: найден обходной маршрут"
            else
                stuckCoins[currentTarget] = now + FAILED_COIN_COOLDOWN
                aiStatus = "выше Y:8: безопасный обход не найден, ищу другую монету"
                setTargetCoin(nil)
                resetMovement()
                clearPathVisual()
                return
            end
        end

        -- For ordinary targets, use a full native path for long distances.
        -- This block is reached only for targets at or below the Y:8 limit.
        if (not path or #path == 0) and directDistance > CELL_SIZE * WINDOW_RADIUS then
            path = computeNativePath(hrp.Position, targetPos, now)
            reached = path ~= nil
        end

        if not path or #path == 0 then
            path, reached = findPathAStar(hrp.Position, targetPos)
        end

        -- If A* found only a short/partial segment, retry native pathfinding.
        if (not path or #path == 0 or (not reached and #path <= 2)) then
            local native = computeNativePath(hrp.Position, targetPos, now)
            if native and #native > 0 then path = native; reached = true end
        end
        if not path or #path == 0 then
            markUnreachable(currentTarget, targetPos, hrp.Position)
            setTargetCoin(nil)
            clearPathVisual()
            return
        end
        currentWaypoints = path
        if not reached or not highTargetRoute.currentRouteIsLearned then
            highTargetRoute.currentRouteIsLearned = false
        end
        highTargetRoute.routeBuildCount = (highTargetRoute.routeBuildCount or 0) + 1
        highTargetRoute.lastRouteBuildDistance = studsToTarget
        waypointIndex = 1
        -- Не сбрасываем счётчик прыжков при перестроении маршрута:
        -- иначе пять неудачных попыток никогда не накопятся.
        progStartTime = now
        local firstRouteWp = currentWaypoints[waypointIndex]
        progStartDist = firstRouteWp and (hrp.Position - firstRouteWp.pos).Magnitude or studsToTarget
        highTargetRoute.progressWaypointIndex = waypointIndex
        updatePathVisualLive(hrp, targetPos, true)
    end

    while waypointIndex <= #currentWaypoints do
        local wp = currentWaypoints[waypointIndex]
        local dXZ = Vector3.new(hrp.Position.X - wp.pos.X, 0, hrp.Position.Z - wp.pos.Z).Magnitude
        local dY = math.abs(hrp.Position.Y - wp.pos.Y)
        if dXZ < WAYPOINT_REACH_DIST and dY < 3.8 then
            aiRecord(wp.pos, true)
            waypointIndex += 1
        else break end
    end

    local wp = (waypointIndex <= #currentWaypoints) and currentWaypoints[waypointIndex] or nil
    local aimPos = wp and wp.pos or targetPos
    local aimJump = wp and wp.jump or false

    -- CONTINUOUS ROUTE LOOKAHEAD:
    -- Grid waypoints are only 2 studs apart. Sending Humanoid:MoveTo to every
    -- tiny point makes it brake at each point before the next loop can advance.
    -- On a straight, level, jump-free section, aim several points ahead instead.
    -- The waypointIndex loop above still records each passed point, and turns,
    -- jumps, and height changes keep their own precise waypoint targets.
    if wp and not wp.jump and not (not aiLearningEnabled and highTargetRoute.currentRouteIsLearned) then
        local previousPos = wp.pos
        local firstDelta = Vector3.new(
            wp.pos.X - hrp.Position.X, 0, wp.pos.Z - hrp.Position.Z
        )
        local firstDir = firstDelta.Magnitude > 0.35 and firstDelta.Unit or nil
        local lookAheadLimit = math.min(#currentWaypoints, waypointIndex + 4)
        for lookIndex = waypointIndex + 1, lookAheadLimit do
            local candidate = currentWaypoints[lookIndex]
            if not candidate or candidate.jump then break end
            if math.abs(candidate.pos.Y - previousPos.Y) > 1.0 then break end
            local segment = Vector3.new(
                candidate.pos.X - previousPos.X, 0,
                candidate.pos.Z - previousPos.Z
            )
            if segment.Magnitude < 0.1 then
                previousPos = candidate.pos
            else
                local segmentDir = segment.Unit
                if firstDir and segmentDir:Dot(firstDir) < 0.94 then break end
                local towardCandidate = Vector3.new(
                    candidate.pos.X - hrp.Position.X, 0,
                    candidate.pos.Z - hrp.Position.Z
                )
                if firstDir and towardCandidate.Magnitude > 0.1
                    and towardCandidate.Unit:Dot(firstDir) < 0.94 then break end
                aimPos = candidate.pos
                previousPos = candidate.pos
            end
        end
    end

    local diff = aimPos - hrp.Position
    local flat = Vector3.new(diff.X,0,diff.Z)

    if flat.Magnitude > 0.15 then
        -- Движение к waypoint продолжается независимо от прыжка.
        issueMoveTo(hum, aimPos, now, false)

        -- СПУСК: если следующая точка ниже текущего положения, не прыгаем.
        -- PathfindingService иногда помечает переход через ступень как Jump,
        -- хотя вниз нужно просто сойти по лестнице/ступенькам.
        local descending = diff.Y < -0.9
        if descending then
            -- При спуске полностью отключаем и waypoint-jump, и проверку
            -- препятствий: вертикальная грань следующей ступени не должна
            -- ошибочно восприниматься как стена для перепрыгивания.
            aiStatus = "спуск по ступеням: иду пешком"
        elseif aimJump then
            doJump(hum, now, false, "waypoint")
        elseif diff.Y > 1.5 and diff.Y <= highTargetRoute.maxY and flat.Magnitude < 5.5 then
            doJump(hum, now, false, "height")
        else
            -- На ровном свободном участке обычных прыжков нет.
            -- Прыжок разрешён только при обнаруженном препятствии впереди.
            checkObstacleJumpAhead(hum, hrp, flat, now, aimPos)
        end
    else
        -- Прыжок с места допустим только для подъёма, но не для спуска.
        if diff.Y > 1.5 and diff.Y <= highTargetRoute.maxY then
            doJump(hum, now, false, "height")
        end
    end

    updatePathVisualLive(hrp, targetPos, false)
end

-- ===== TP =====
local function getNearestTPCoin()
    ensureInitialized()
    local _, hrp = getCharacterParts()
    if not hrp then return nil end
    local now = tick()
    local bestCoin, bestDist = nil, math.huge
    local stale = {}
    for coin in pairs(coinCache) do
        if not coin or not coin.Parent or not isCoinObject(coin) then table.insert(stale, coin)
        else
            local pos = getCoinPosition(coin)
            if pos then
                local d = (hrp.Position - pos).Magnitude
                local blocked = tpCoinCooldowns[coin] or 0
                if d <= SEARCH_RADIUS and now >= blocked and d < bestDist then bestCoin, bestDist = coin, d end
            end
        end
    end
    for _, c in ipairs(stale) do removeCoin(c); tpCoinCooldowns[c] = nil end
    return bestCoin, bestDist
end

local function teleportToCoin(coin)
    if tpBusy or not tpEnabled or destroyed or not coin or not coin.Parent then return false end
    local hum, hrp = getCharacterParts()
    local pos = getCoinPosition(coin)
    if not hum or hum.Health <= 0 or not hrp or not pos then return false end
    local now = tick()
    if now - tpLastTeleport < math.max(0.05, tonumber(tpInterval) or 0.45) then return false end
    tpBusy = true
    local rot = hrp.CFrame - hrp.Position
    local dest = pos + Vector3.new(0, TELEPORT_HEIGHT, 0)
    local ok = pcall(function()
        local char = player.Character
        if not char or not char.Parent then error("no char") end
        char:PivotTo(CFrame.new(dest) * rot)
    end)
    if ok then
        tpLastTeleport = tick()
        tpCoinCooldowns[coin] = tpLastTeleport + TELEPORT_COIN_COOLDOWN
        local old = currentTarget
        currentTarget = coin
        if old and old ~= coin then refreshCoinAdornment(old) end
        refreshCoinAdornment(coin)
        task.wait(TELEPORT_WAIT)
    end
    tpBusy = false
    return ok
end

local function ensureTpLoop()
    if tpLoopRunning or destroyed then return end
    tpLoopRunning = true
    task.spawn(function()
        while not destroyed and tpLoopRunning and env.CoinBotToken == myToken do
            if not (tpEnabled and tpAutoFarm) then
                tpLoopRunning = false
                break
            end
            local coin = getNearestTPCoin()
            if coin then
                local ok = teleportToCoin(coin)
                if not ok then task.wait(0.15) end
            else
                if tick() - lastScanTime >= RESCAN_INTERVAL then safeScan() end
                task.wait(0.3)
            end
            task.wait(math.max(0.05, tonumber(tpInterval) or 0.45))
        end
        tpLoopRunning = false
    end)
end

-- ===== RUNTIME LOOP =====
local statusLabel

local function ensureRuntimeLoop()
    if runtimeLoopRunning or destroyed then return end
    runtimeLoopRunning = true
    task.spawn(function()
        while not destroyed and runtimeLoopRunning and env.CoinBotToken == myToken do
            if not isRunning and not hitboxEnabled then
                runtimeLoopRunning = false
                break
            end
            local now = tick()
            local okStep, stepErr = pcall(function()
                if isRunning then
                    ensureInitialized()
                    processMovement()
                    aiSaveMemory(false)

                    local totalCoins = 0
                    for coin in pairs(coinCache) do
                        if coin and coin.Parent then totalCoins += 1 end
                    end
                    if statusLabel and statusLabel.Parent then
                        if currentTarget and currentTarget.Parent then
                            local pos = getCoinPosition(currentTarget)
                            local _, hrp = getCharacterParts()
                            if pos and hrp then
                                local targetName = tostring(currentTarget.Name or "?")
                                if #targetName > 18 then targetName = string.sub(targetName, 1, 18) .. "…" end
                                statusLabel.Text = "Монет: "..totalCoins..
                                    " | объект: "..targetName..
                                    " | цель: "..math.floor((Vector3.new(hrp.Position.X,0,hrp.Position.Z)-Vector3.new(pos.X,0,pos.Z)).Magnitude).." studs"..
                                    " | ΔY: "..string.format("%.1f", pos.Y - hrp.Position.Y)..
                                    " | прыжков: "..stuckJumpCount..
                                    " | штрафы: "..penaltyPoints..
                                    " | AI: "..aiStatus
                            end
                        elseif totalCoins == 0 then
                            statusLabel.Text = "Монет не найдено | AI: "..aiStatus
                        else
                            statusLabel.Text = "Монет: "..totalCoins.." | ищу доступную... | AI: "..aiStatus
                        end
                    end
                end
                if hitboxEnabled then processHitboxQueue(now) end
            end)
            if not okStep then
                warn("[CoinBot] runtime step error: " .. tostring(stepErr))
                task.wait(0.35)
            else
                task.wait(LOOP_DELAY)
            end
        end
        runtimeLoopRunning = false
    end)
end

-- ===== UI =====
local function attachScreenGui(gui)
    local okGet, gethuiFn = pcall(function() return gethui end)
    if okGet and type(gethuiFn) == "function" then
        local okHui, hui = pcall(gethuiFn)
        if okHui and hui then
            local okP = pcall(function() gui.Parent = hui end)
            if okP and gui.Parent == hui then return true end
        end
    end
    local okPG, pg = pcall(function() return player:WaitForChild("PlayerGui", 10) end)
    if okPG and pg then
        local okP = pcall(function() gui.Parent = pg end)
        if okP and gui.Parent == pg then return true end
    end
    local okCG, cg = pcall(function() return game:GetService("CoreGui") end)
    if okCG and cg then
        local okP = pcall(function() gui.Parent = cg end)
        if okP and gui.Parent == cg then return true end
    end
    return false
end

local PURPLE = Color3.fromRGB(142,76,255)
local PURPLE_DARK = Color3.fromRGB(75,35,130)
local BLACK = Color3.fromRGB(17,15,23)
local PANEL = Color3.fromRGB(29,25,38)
local MUTED = Color3.fromRGB(91,83,108)
local WHITE = Color3.fromRGB(245,241,255)
local GREEN = Color3.fromRGB(43,170,95)
local RED = Color3.fromRGB(165,55,70)

local L = {
    RU = {
        title="COINBOT", tabLegit="Легит (бот)", tabTP="ТП (высокий шанс бана)",
        path="Отображение пути бота", hitbox="Хитбокс монеты", hitboxSize="Размер хитбокса",
        autoFarm="Автофарм", searchRadius="Дальность поиска пути", aiLearning="Обучение AI",
        tp="Телепортация", tpInterval="Скорость / интервал ТП", tpHitbox="Хитбокс монеты (ТП)",
        tpHitboxSize="Размер хитбокса (ТП)", tpAuto="Автофарм (повторять ТП)",
        on="ВКЛ", off="ВЫКЛ", ready="Всё выключено", botOff="Бот выключен",
        searching="Поиск монет...", coins="Монет", target="цель", studs="студов",
        findCoin="ищу доступную...", noCoins="Монет не найдено", tpOn="Телепортация включена",
        tpOff="Телепортация выключена", tpAutoOn="TP-автофарм включён", tpAutoOff="TP-автофарм выключен",
        aiOn="Обучение AI включено", aiOff="Обучение AI выключено", jumps="прыжков", penalty="штрафы",
        discordTitle="Загляни в наш Discord!",
        discordDescription="Нажми кнопку — ссылка скопируется,\nи откроется основное окно CoinBot.",
        discordButton="СКОПИРОВАТЬ ССЫЛКУ И ПРОДОЛЖИТЬ",
    },
    ENG = {
        title="COINBOT", tabLegit="Legit bot", tabTP="TP (high ban risk)",
        path="Show bot path", hitbox="Coin hitbox", hitboxSize="Hitbox size",
        autoFarm="Auto farm", searchRadius="Search radius", aiLearning="AI learning",
        tp="Teleport", tpInterval="Teleport interval", tpHitbox="Coin hitbox (TP)",
        tpHitboxSize="Hitbox size (TP)", tpAuto="Auto farm (repeat TP)",
        on="ON", off="OFF", ready="All disabled", botOff="Bot disabled",
        searching="Searching coins...", coins="Coins", target="target", studs="studs",
        findCoin="looking for available...", noCoins="No coins found", tpOn="Teleport enabled",
        tpOff="Teleport disabled", tpAutoOn="TP auto farm on", tpAutoOff="TP auto farm off",
        aiOn="AI learning on", aiOff="AI learning off", jumps="jumps", penalty="penalties",
        discordTitle="Join our Discord!",
        discordDescription="Click the button to copy the invite link\nand open the main CoinBot window.",
        discordButton="COPY INVITE LINK AND CONTINUE",
    }
}
local language = "RU"
local function tr(key) return L[language][key] or key end

local screenGui = Instance.new("ScreenGui")
screenGui.Name = "CoinBotUnifiedUI"
screenGui.ResetOnSpawn = false
screenGui.IgnoreGuiInset = true
screenGui.DisplayOrder = 999999
if not attachScreenGui(screenGui) then
    warn("[CoinBot] GUI failed")
    screenGui:Destroy()
    return
end

local function corner(obj, r)
    local c = Instance.new("UICorner"); c.CornerRadius = UDim.new(0, r or 8); c.Parent = obj
end

local function makeLabel(parent, text, size, pos, fs, color)
    local o = Instance.new("TextLabel")
    o.BackgroundTransparency = 1
    o.Size, o.Position = size, pos
    o.Font = Enum.Font.Gotham
    o.TextSize = fs or 13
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
frame.Size = UDim2.new(0, 620, 0, 430)
frame.Position = UDim2.new(0.5, -310, 0, 70)
frame.BackgroundColor3 = BLACK
frame.BorderSizePixel = 0
frame.Parent = screenGui
frame.Visible = false -- Сначала показываем приветственное окно Discord
corner(frame, 12)
local stroke = Instance.new("UIStroke"); stroke.Color = PURPLE; stroke.Thickness = 1.5; stroke.Parent = frame

local top = Instance.new("Frame")
top.Size = UDim2.new(1,0,0,46)
top.BackgroundColor3 = Color3.fromRGB(35,25,51)
top.BorderSizePixel = 0
top.Parent = frame
corner(top, 12)

local headerTitle = makeLabel(top, tr("title"), UDim2.new(0,180,1,0), UDim2.new(0,16,0,0), 16, WHITE)
headerTitle.Font = Enum.Font.GothamBold

local langBtn = makeButton(top, "RU / ENG", UDim2.new(0,82,0,28), UDim2.new(1,-122,0,9), PURPLE_DARK)
local closeBtn = makeButton(top, "×", UDim2.new(0,30,0,28), UDim2.new(1,-38,0,9), RED)

local side = Instance.new("Frame")
side.Size = UDim2.new(0,178,1,-58)
side.Position = UDim2.new(0,10,0,52)
side.BackgroundColor3 = PANEL
side.BorderSizePixel = 0
side.Parent = frame
corner(side, 9)

local legitTabBtn = makeButton(side, tr("tabLegit"), UDim2.new(1,-16,0,42), UDim2.new(0,8,0,12), PURPLE)
local tpTabBtn = makeButton(side, tr("tabTP"), UDim2.new(1,-16,0,52), UDim2.new(0,8,0,62), PURPLE_DARK)

local content = Instance.new("Frame")
content.Size = UDim2.new(1,-202,1,-68)
content.Position = UDim2.new(0,192,0,56)
content.BackgroundColor3 = PANEL
content.BorderSizePixel = 0
content.Parent = frame
corner(content, 9)

local pageTitle = makeLabel(content, tr("tabLegit"), UDim2.new(1,-24,0,32), UDim2.new(0,14,0,8), 16, WHITE)
pageTitle.Font = Enum.Font.GothamBold

statusLabel = makeLabel(content, tr("ready"), UDim2.new(1,-24,0,34), UDim2.new(0,14,1,-42), 10, MUTED)
statusLabel.TextWrapped = true
local statusKey = "ready"
local function setStatusKey(key)
    statusKey = key
    statusLabel.Text = tr(key)
end

local legitPage = Instance.new("Frame")
legitPage.Size = UDim2.new(1,-20,1,-92)
legitPage.Position = UDim2.new(0,10,0,44)
legitPage.BackgroundTransparency = 1
legitPage.Parent = content

local tpPage = legitPage:Clone()
tpPage.Name = "TPPage"
tpPage.Parent = content
tpPage.Visible = false

local legitRefreshers, tpRefreshers = {}, {}

local function makeToggle(parent, y, key, getter, setter)
    local label = makeLabel(parent, tr(key), UDim2.new(0.68,-8,0,32), UDim2.new(0,8,0,y), 12, WHITE)
    local button = makeButton(parent, "", UDim2.new(0,82,0,28), UDim2.new(1,-90,0,y+1), MUTED)
    local function refresh()
        local on = getter()
        label.Text = tr(key)
        button.Text = on and tr("on") or tr("off")
        button.BackgroundColor3 = on and GREEN or MUTED
    end
    button.MouseButton1Click:Connect(function()
        setter(not getter())
        refresh()
    end)
    refresh()
    return refresh
end

local function makeSlider(parent, y, key, minV, maxV, initial, callback, suffix)
    local label = makeLabel(parent, "", UDim2.new(1,-18,0,20), UDim2.new(0,8,0,y), 11, WHITE)
    local track = Instance.new("TextButton")
    track.Text = ""
    track.AutoButtonColor = false
    track.Size = UDim2.new(1,-20,0,10)
    track.Position = UDim2.new(0,10,0,y+26)
    track.BackgroundColor3 = Color3.fromRGB(65,57,78)
    track.BorderSizePixel = 0
    track.Parent = parent
    corner(track, 6)
    local fill = Instance.new("Frame")
    fill.Size = UDim2.new(0,0,1,0)
    fill.BackgroundColor3 = PURPLE
    fill.BorderSizePixel = 0
    fill.Parent = track
    corner(fill, 6)
    local knob = Instance.new("Frame")
    knob.Size = UDim2.new(0,14,0,14)
    knob.AnchorPoint = Vector2.new(0.5,0.5)
    knob.Position = UDim2.new(0,0,0.5,0)
    knob.BackgroundColor3 = WHITE
    knob.BorderSizePixel = 0
    knob.Parent = track
    corner(knob, 8)
    local value = initial
    local dragging = false
    local function setValue(v)
        value = math.clamp(math.floor(v+0.5), minV, maxV)
        local alpha = (value - minV)/(maxV - minV)
        fill.Size = UDim2.new(alpha,0,1,0)
        knob.Position = UDim2.new(alpha,0,0.5,0)
        label.Text = tr(key)..": "..tostring(value)..(suffix or "")
        callback(value)
    end
    local function setFromX(x)
        local alpha = math.clamp((x - track.AbsolutePosition.X)/math.max(1, track.AbsoluteSize.X), 0, 1)
        setValue(minV + alpha*(maxV - minV))
    end
    track.InputBegan:Connect(function(input)
        if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
            dragging = true
            setFromX(input.Position.X)
        end
    end)
    table.insert(connections, UIS.InputChanged:Connect(function(input)
        if dragging and (input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch) then
            setFromX(input.Position.X)
        end
    end))
    table.insert(connections, UIS.InputEnded:Connect(function(input)
        if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then dragging = false end
    end))
    setValue(initial)
    return function() setValue(value) end
end

local y = 8
legitRefreshers[#legitRefreshers+1] = makeToggle(legitPage, y, "path", function() return pathEnabled end, function(v)
    pathEnabled = v
    if not v then clearPathVisual() else forceRepath = true end
end)
y += 42
legitRefreshers[#legitRefreshers+1] = makeToggle(legitPage, y, "hitbox", function() return legitHitboxEnabled end, function(v)
    legitHitboxEnabled = v
    hitboxEnabled = legitHitboxEnabled or tpHitboxEnabled
    if hitboxEnabled then
        ensureInitialized()
        cleanCoinCache()
        queueAllHitboxes()
        ensureRuntimeLoop()
    else
        if not isRunning then clearAllAdornments() else queueAllHitboxes() end
    end
end)
y += 36
legitRefreshers[#legitRefreshers+1] = makeSlider(legitPage, y, "hitboxSize", 1, 100, hitboxSizeValue, function(v)
    hitboxSizeValue = v
    hitboxPaddingScale = 0.1 + (v/100)*2.9
    if hitboxEnabled then queueAllHitboxes(); ensureRuntimeLoop() end
end, "%")
y += 58
local aiBtnRefresh
legitRefreshers[#legitRefreshers+1] = makeToggle(legitPage, y, "autoFarm", function() return isRunning end, function(v)
    isRunning = v
    if v then
        ensureInitialized()
        for k in pairs(stuckCoins) do stuckCoins[k] = nil end
        resetMovement()
        ensureRuntimeLoop()
        setStatusKey("searching")
    else
        stopHumanoid()
        resetMovement()
        clearPathVisual()
        if currentTarget then
            local old = currentTarget
            currentTarget = nil
            refreshCoinAdornment(old)
        end
        setStatusKey("botOff")
    end
end)
y += 42
legitRefreshers[#legitRefreshers+1] = makeSlider(legitPage, y, "searchRadius", 100, 600, SEARCH_RADIUS, function(v) SEARCH_RADIUS = v end, " studs")
y += 58
aiBtnRefresh = makeToggle(legitPage, y, "aiLearning", function() return aiLearningEnabled end, function(v)
    aiLearningEnabled = v
    ensureAILoaded()
    if v then
        aiSaveMemory(true)
        setStatusKey("aiOn")
    else
        aiSaveMemory(true)
        setStatusKey("aiOff")
    end
end)

local ty = 8
tpRefreshers[#tpRefreshers+1] = makeToggle(tpPage, ty, "tp", function() return tpEnabled end, function(v)
    tpEnabled = v
    if v and not tpAutoFarm then
        task.spawn(function()
            local coin = getNearestTPCoin()
            if coin then teleportToCoin(coin) end
        end)
    end
    setStatusKey(v and "tpOn" or "tpOff")
end)
ty += 42
tpRefreshers[#tpRefreshers+1] = makeSlider(tpPage, ty, "tpInterval", 0, 10, 1, function(v)
    tpInterval = v == 0 and 0.05 or v
end, " sec")
ty += 58
tpRefreshers[#tpRefreshers+1] = makeToggle(tpPage, ty, "tpHitbox", function() return tpHitboxEnabled end, function(v)
    tpHitboxEnabled = v
    hitboxEnabled = legitHitboxEnabled or tpHitboxEnabled
    if hitboxEnabled then
        ensureInitialized()
        cleanCoinCache()
        queueAllHitboxes()
        ensureRuntimeLoop()
    else
        if not isRunning then clearAllAdornments() else queueAllHitboxes() end
    end
end)
ty += 36
tpRefreshers[#tpRefreshers+1] = makeSlider(tpPage, ty, "tpHitboxSize", 1, 100, tpHitboxSizeValue, function(v)
    tpHitboxSizeValue = v
    tpHitboxPaddingScale = 0.1 + (v/100)*2.9
    if hitboxEnabled then queueAllHitboxes(); ensureRuntimeLoop() end
end, "%")
ty += 58
tpRefreshers[#tpRefreshers+1] = makeToggle(tpPage, ty, "tpAuto", function() return tpAutoFarm end, function(v)
    tpAutoFarm = v
    if v then
        tpEnabled = true
        ensureInitialized()
        ensureTpLoop()
        setStatusKey("tpAutoOn")
    else
        setStatusKey("tpAutoOff")
    end
    for _, f in ipairs(tpRefreshers) do f() end
end)

local function showTab(tab)
    local isLegit = tab == "LEGIT"
    legitPage.Visible = isLegit
    tpPage.Visible = not isLegit
    pageTitle.Text = isLegit and tr("tabLegit") or tr("tabTP")
    legitTabBtn.BackgroundColor3 = isLegit and PURPLE or PURPLE_DARK
    tpTabBtn.BackgroundColor3 = not isLegit and PURPLE or PURPLE_DARK
end
legitTabBtn.MouseButton1Click:Connect(function() showTab("LEGIT") end)
tpTabBtn.MouseButton1Click:Connect(function() showTab("TP") end)

local function applyLanguage()
    headerTitle.Text = tr("title")
    legitTabBtn.Text = tr("tabLegit")
    tpTabBtn.Text = tr("tabTP")
    pageTitle.Text = (legitPage.Visible) and tr("tabLegit") or tr("tabTP")
    for _, f in ipairs(legitRefreshers) do f() end
    for _, f in ipairs(tpRefreshers) do f() end
    if statusKey then statusLabel.Text = tr(statusKey) end
    if env.CoinBotDiscordUI and env.CoinBotDiscordUI.applyLanguage then
        env.CoinBotDiscordUI.applyLanguage()
    end
end

langBtn.MouseButton1Click:Connect(function()
    language = (language == "RU") and "ENG" or "RU"
    applyLanguage()
end)

-- Перетаскивание
local dragging, dragStart, startPos = false, nil, nil
top.InputBegan:Connect(function(input)
    if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
        dragging = true
        dragStart = input.Position
        startPos = frame.Position
        input.Changed:Connect(function()
            if input.UserInputState == Enum.UserInputState.End then dragging = false end
        end)
    end
end)
table.insert(connections, UIS.InputChanged:Connect(function(input)
    if dragging and (input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch) then
        local delta = input.Position - dragStart
        local viewport = camera.ViewportSize
        local newX = startPos.X.Offset + delta.X
        local newY = startPos.Y.Offset + delta.Y
        newX = math.clamp(newX, -frame.AbsoluteSize.X + 80, viewport.X - 80)
        newY = math.clamp(newY, 0, viewport.Y - 50)
        frame.Position = UDim2.new(startPos.X.Scale, newX, startPos.Y.Scale, newY)
    end
end))

-- ===== ПРИВЕТСТВЕННОЕ ОКНО DISCORD =====
-- UI-объекты хранятся в окружении исполнителя, без новых локальных переменных.
env.CoinBotDiscordUI = {}
env.CoinBotDiscordUI.invite = "https://discord.gg/cqM7WRzJG"
env.CoinBotDiscordUI.intro = Instance.new("Frame")
env.CoinBotDiscordUI.intro.Name = "CoinBotDiscordIntro"
env.CoinBotDiscordUI.intro.Size = UDim2.new(0, 430, 0, 230)
env.CoinBotDiscordUI.intro.Position = UDim2.new(0.5, -215, 0.5, -115)
env.CoinBotDiscordUI.intro.BackgroundColor3 = BLACK
env.CoinBotDiscordUI.intro.BorderSizePixel = 0
env.CoinBotDiscordUI.intro.ZIndex = 20
env.CoinBotDiscordUI.intro.Parent = screenGui
corner(env.CoinBotDiscordUI.intro, 14)
env.CoinBotDiscordUI.stroke = Instance.new("UIStroke")
env.CoinBotDiscordUI.stroke.Color = PURPLE
env.CoinBotDiscordUI.stroke.Thickness = 2
env.CoinBotDiscordUI.stroke.Parent = env.CoinBotDiscordUI.intro

env.CoinBotDiscordUI.title = Instance.new("TextLabel")
env.CoinBotDiscordUI.title.BackgroundTransparency = 1
env.CoinBotDiscordUI.title.Size = UDim2.new(1, -112, 0, 58)
env.CoinBotDiscordUI.title.Position = UDim2.new(0, 15, 0, 25)
env.CoinBotDiscordUI.title.Font = Enum.Font.GothamBold
env.CoinBotDiscordUI.title.Text = tr("discordTitle")
env.CoinBotDiscordUI.title.TextColor3 = WHITE
env.CoinBotDiscordUI.title.TextSize = 21
env.CoinBotDiscordUI.title.TextWrapped = true
env.CoinBotDiscordUI.title.ZIndex = 21
env.CoinBotDiscordUI.title.Parent = env.CoinBotDiscordUI.intro

env.CoinBotDiscordUI.langButton = Instance.new("TextButton")
env.CoinBotDiscordUI.langButton.Size = UDim2.new(0, 76, 0, 28)
env.CoinBotDiscordUI.langButton.Position = UDim2.new(1, -91, 0, 12)
env.CoinBotDiscordUI.langButton.BackgroundColor3 = PURPLE_DARK
env.CoinBotDiscordUI.langButton.BorderSizePixel = 0
env.CoinBotDiscordUI.langButton.Font = Enum.Font.GothamBold
env.CoinBotDiscordUI.langButton.Text = "RU / ENG"
env.CoinBotDiscordUI.langButton.TextColor3 = WHITE
env.CoinBotDiscordUI.langButton.TextSize = 11
env.CoinBotDiscordUI.langButton.ZIndex = 22
env.CoinBotDiscordUI.langButton.Parent = env.CoinBotDiscordUI.intro
corner(env.CoinBotDiscordUI.langButton, 7)

env.CoinBotDiscordUI.applyLanguage = function()
    env.CoinBotDiscordUI.title.Text = tr("discordTitle")
    env.CoinBotDiscordUI.description.Text = tr("discordDescription")
    env.CoinBotDiscordUI.button.Text = tr("discordButton")
end
env.CoinBotDiscordUI.langButton.MouseButton1Click:Connect(function()
    language = (language == "RU") and "ENG" or "RU"
    applyLanguage()
    env.CoinBotDiscordUI.applyLanguage()
end)

env.CoinBotDiscordUI.description = Instance.new("TextLabel")
env.CoinBotDiscordUI.description.BackgroundTransparency = 1
env.CoinBotDiscordUI.description.Size = UDim2.new(1, -36, 0, 42)
env.CoinBotDiscordUI.description.Position = UDim2.new(0, 18, 0, 88)
env.CoinBotDiscordUI.description.Font = Enum.Font.Gotham
env.CoinBotDiscordUI.description.Text = tr("discordDescription")
env.CoinBotDiscordUI.description.TextColor3 = Color3.fromRGB(190, 181, 205)
env.CoinBotDiscordUI.description.TextSize = 13
env.CoinBotDiscordUI.description.TextWrapped = true
env.CoinBotDiscordUI.description.ZIndex = 21
env.CoinBotDiscordUI.description.Parent = env.CoinBotDiscordUI.intro

env.CoinBotDiscordUI.button = Instance.new("TextButton")
env.CoinBotDiscordUI.button.Size = UDim2.new(1, -48, 0, 46)
env.CoinBotDiscordUI.button.Position = UDim2.new(0, 24, 1, -67)
env.CoinBotDiscordUI.button.BackgroundColor3 = PURPLE_DARK
env.CoinBotDiscordUI.button.BorderSizePixel = 0
env.CoinBotDiscordUI.button.Font = Enum.Font.GothamBold
env.CoinBotDiscordUI.button.Text = tr("discordButton")
env.CoinBotDiscordUI.button.TextColor3 = WHITE
env.CoinBotDiscordUI.button.TextSize = 13
env.CoinBotDiscordUI.button.TextWrapped = true
env.CoinBotDiscordUI.button.ZIndex = 21
env.CoinBotDiscordUI.button.Parent = env.CoinBotDiscordUI.intro
corner(env.CoinBotDiscordUI.button, 9)

env.CoinBotDiscordUI.button.MouseButton1Click:Connect(function()
    local copied = false
    if type(setclipboard) == "function" then
        copied = pcall(setclipboard, env.CoinBotDiscordUI.invite)
    end
    if not copied and type(toclipboard) == "function" then
        copied = pcall(toclipboard, env.CoinBotDiscordUI.invite)
    end
    if not copied then
        warn("[CoinBot] Clipboard API недоступен; ссылка: " .. env.CoinBotDiscordUI.invite)
    end
    env.CoinBotDiscordUI.intro:Destroy()
    frame.Visible = true
end)

-- ===== ОЧИСТКА =====
env.CoinBotCleanup = function()
    if destroyed then return end
    aiSaveMemory(true)
    destroyed = true
    runtimeLoopRunning = false
    tpLoopRunning = false
    isRunning = false
    hitboxEnabled = false
    pathEnabled = false
    tpEnabled = false
    tpAutoFarm = false
    tpBusy = false
    tpHitboxEnabled = false
    legitHitboxEnabled = false
    wallRecovery = nil
    stopHumanoid()
    clearPathVisual()
    clearAllAdornments()
    for _, conn in ipairs(connections) do pcall(function() conn:Disconnect() end) end
    connections = {}
    if pathFolder then pcall(function() pathFolder:Destroy() end); pathFolder = nil end
    if screenGui then pcall(function() screenGui:Destroy() end); screenGui = nil end
    if env.CoinBotToken == myToken then env.CoinBotToken = nil end
    env.CoinBotCleanup = nil
end
closeBtn.MouseButton1Click:Connect(function() env.CoinBotCleanup() end)
end

local ok, err = xpcall(CoinBotBoot, function(e)
    local message = tostring(e)
    if debug and type(debug.traceback) == "function" then
        return debug.traceback(message, 2)
    end
    return message
end)
if not ok then
    warn("[CoinBot] STARTUP CRASH:\n" .. tostring(err))
    local env2 = _G
    if type(getgenv) == "function" then
        local good, value = pcall(getgenv)
        if good and type(value) == "table" then env2 = value end
    end
    pcall(function() env2.CoinBotBootError = tostring(err) end)
end
