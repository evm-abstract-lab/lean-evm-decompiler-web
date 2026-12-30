import Viewer
import Viewer.Signatures
import Decompiler.High.Artifact
import Std.Http.Server

open Lean Std Std.Http Std.Async

private def indexPage := include_str "web" / "index.html"

/-- The demo uses the exact runtime from the pinned core regression, without
    an RPC request or a second bytecode copy in the viewer repository. Only
    the two explicit sample pages include a hex image. -/
private def home (sample : Option String) : String :=
  let (title,src) := match sample with
    | some "router02" =>
      ("Router02", include_str ".lake" / "packages" / "lean_evm_decompiler" / "Tests" / "Fixtures" / "router02.hex")
    | some "weth9" =>
      ("WETH9", include_str ".lake" / "packages" / "lean_evm_decompiler" / "Tests" / "Fixtures" / "weth9.hex")
    | _ => ("","")
  let hex := src.trimAscii.toString
  if hex.isEmpty || !(hex.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then indexPage
  else
    let tag := "<textarea id=\"raw-source\""
    let named := tag ++ " data-example=\"" ++ title.toLower ++ "\" data-title=\"" ++ title ++ "\""
    (indexPage.replace tag named).replace "</textarea>" ("0x" ++ hex ++ "</textarea>")

private def style := include_str "web" / "viewer.css"
private def script := include_str "web" / "viewer.js"
private def explorer := include_str "web" / "artifact.js"
private def sections := include_str "web" / "sections.js"
private def langHelp := include_str "web" / "lang-help.js"
private def langSemantics := include_str "web" / "lang-semantics.js"

/-- A small first write lets the connection start draining while the remaining
    bytes are pulled in larger pieces. The size advertised stays exact. -/
private def responsePiece (data : ByteArray) (start : Nat) : ByteArray × Nat :=
  let stop := min data.size (start + if start == 0 then 32768 else 1048576)
  (data.extract start stop, stop)

private theorem responsePiece_spec (data : ByteArray) (start : Nat) (h : start < data.size) :
    let (part, stop) := responsePiece data start
    start < stop ∧ stop ≤ data.size ∧ part.size = stop - start ∧
      part ++ data.extract stop data.size = data.extract start data.size := by
  unfold responsePiece
  dsimp only
  generalize hk : (if start == 0 then 32768 else 1048576 : Nat) = k
  have : 0 < k := by split at hk <;> omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [ByteArray.size_extract]
    omega
  · exact (ByteArray.extract_eq_extract_append_extract _ (by omega) (by omega)).symm

/-- Pull directly from the immutable result without starting a producer task.
    The selector consumes bytes only after it wins the race. -/
private def responseBody (data : ByteArray) : Async Body.Any := do
  let cursor ← Mutex.new (0 : Nat)
  let take : Async (Option Chunk) := cursor.atomically do
    let start ← get
    if start ≥ data.size then return none
    let (part, stop) := responsePiece data start
    set stop
    return some (.ofByteArray part)
  let ready : Selector (Option Chunk) := {
    tryFn := some <$> take
    registerFn := fun waiter => waiter.race (pure ()) fun promise => do
      promise.resolve (.ok (← take))
    unregisterFn := pure ()
  }
  return {
    recv := take
    close := cursor.atomically (set data.size)
    isClosed := cursor.atomically do return (← get) ≥ data.size
    tryRecv := some <$> take
    recvSelector := ready
    getKnownSize := cursor.atomically do return some (.fixed (data.size - (← get)))
    setKnownSize := fun _ => pure ()
  }


private def respond (status : Status) (mime body : String) : ContextAsync (Response Body.Any) := do
  let base := Response.new.status status |>.header! "Content-Type" mime |>.header! "Cache-Control" "no-store"
    |>.header! "X-Content-Type-Options" "nosniff"
  let data := body.toUTF8
  if data.size ≤ 65536 then return ← base.fromBytes data
  return base.body (← responseBody data)

private def problem (status : Status) (code message : String) : ContextAsync (Response Body.Any) :=
  respond status "application/json; charset=utf-8"
    (Json.mkObj [("error",Json.mkObj [("code",toJson code),("message",toJson message)])]).compress

private def handle (service : Viewer.Service) (signatures : ByteArray) (req : Request Body.Stream) : ContextAsync (Response Body.Any) := do
  let path := toString req.line.uri.path
  let isArtifact := path == "/api/artifact"
  unless req.line.method == .get || (isArtifact && req.line.method == .post) do
    return ← (Response.new.status .methodNotAllowed
      |>.header! "Allow" (if isArtifact then "GET, POST" else "GET") |>.text "Method not allowed")
  match path with
  | "/" | "/decompiler" =>
    respond .ok "text/html; charset=utf-8" (home (req.line.uri.query.get "example"))
  | "/viewer.css" => respond .ok "text/css; charset=utf-8" style
  | "/viewer.js" => respond .ok "text/javascript; charset=utf-8" script
  | "/artifact.js" => respond .ok "text/javascript; charset=utf-8" explorer
  | "/sections.js" => respond .ok "text/javascript; charset=utf-8" sections
  | "/lang-help.js" => respond .ok "text/javascript; charset=utf-8" langHelp
  | "/lang-semantics.js" => respond .ok "text/javascript; charset=utf-8" langSemantics
  | "/api/signatures" =>
    let some keys := Viewer.Signatures.keys? ((req.line.uri.query.get "selectors").getD "")
      | return ← problem .badRequest "invalid_selector" "请选择 1 到 64 个四字节选择器。"
    respond .ok "application/json; charset=utf-8" (Viewer.Signatures.resolve signatures keys).compress
  | "/api/artifact" =>
    let query := req.line.uri.query
    let some profile := Decompiler.Reading.Profile.parse ((query.get "context").getD "evm64") |
      return ← problem .badRequest "invalid_context" "入口 gas 策略必须为 evm64 或 unrestricted。"
    -- The HTTP parser caps URIs at 8 KiB. A bounded, UTF-8 POST body supports
    -- complete runtime code without putting pasted bytes into URL history.
    let posted := req.line.method == .post
    if posted && (query.get "source").isSome then
      return ← problem .badRequest "ambiguous_source" "请只通过请求正文提供字节码。"
    let raw ← if posted then do
        try
          let body : String ← req.body.readAll (some 98306)
          pure (some body)
        catch _ => pure none
      else pure (query.get "source")
    if posted && raw.isNone then
      return ← problem .badRequest "invalid_body" "请求正文必须是有效 UTF-8，最多包含 49,152 字节的十六进制代码。"
    let address := (query.get "address").bind Viewer.address?
    let blockHash := (query.get "blockHash").bind Viewer.blockHash?
    unless (raw.isSome && (query.get "address").isNone && (query.get "blockHash").isNone) ||
        (raw.isNone && address.isSome && blockHash.isSome) do
      return ← problem .badRequest "invalid_artifact_input" "请提供原始字节码，或地址与区块哈希。"
    if raw.any (·.utf8ByteSize > 98306) then return ← problem .payloadTooLarge "input_size" "字节码过长。"
    let source := raw.map Decompiler.High.source?
    if let some (.error message) := source then return ← problem .badRequest "invalid_source" message
    unless ← service.slots.tryAcquire do return ← problem .serviceUnavailable "busy" "反编译任务正在运行，请稍后重试。"
    try
      let work ← IO.asTask (prio := .dedicated) (do
        let bytes ← match source,address,blockHash with
          | some (.ok bytes),_,_ => pure bytes
          | _,some a,some h => do Viewer.requireMainnet service.rpc; Viewer.codeAt service.rpc a h
          | _,_,_ => throw (IO.userError "invalid source")
        let start ← IO.monoNanosNow
        let data := (Decompiler.High.artifactWith profile bytes).compress
        let elapsed ← Viewer.measureArtifact start data
        return "{\"analysisMs\":" ++ toString elapsed ++ ",\"artifact\":" ++ data ++ "}")
      let body ← Async.ofAsyncTask work
      respond .ok "application/json; charset=utf-8" body
    catch e =>
      IO.eprintln s!"artifact request failed: {e}"
      problem .badGateway "artifact_failed" "无法读取指定区块的字节码或生成产物。"
    finally service.slots.release
  | "/api/decompile" =>
    let context := (req.line.uri.query.get "context").getD "evm64"
    let some profile := Decompiler.Reading.Profile.parse context |
      return ← problem .badRequest "invalid_context" "阅读上下文必须为 evm64 或 unrestricted。"
    let some detail := Decompiler.Reading.MemoryDetail.parse ((req.line.uri.query.get "detail").getD "adaptive") |
      return ← problem .badRequest "invalid_detail" "内存分析模式必须为 adaptive 或 contextual。"
    let some address := (req.line.uri.query.get "address").bind Viewer.address? |
      return ← problem .badRequest "invalid_address" "请输入以 0x 开头的 40 位十六进制地址。"
    unless ← service.slots.tryAcquire do
      return ← problem .serviceUnavailable "busy" "反编译任务正在运行，请稍后重试。"
    try
      -- RPC I/O and native decompilation must not occupy the HTTP event loop.
      let worker ← IO.asTask (prio := .dedicated) (service.lookup address profile detail)
      match ← Async.ofAsyncTask worker with
      | none => problem .notFound "no_code" "该地址在所查区块没有运行时字节码。"
      | some result => respond .ok "application/json; charset=utf-8" result.compress
    catch e =>
      IO.eprintln s!"decompile request failed: {e}"
      problem .badGateway "lookup_failed" "无法完成查询，请检查主网 RPC 连接后重试。"
    finally
      service.slots.release
  | _ => problem .notFound "not_found" "找不到此页面。"

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println "decompile-web [IPv4 PORT]\nETH_RPC_URL defaults to http://127.0.0.1:8545. The default listener is 127.0.0.1:8787."
    return 0
  let values := if args.isEmpty then ["127.0.0.1","8787"] else args
  let [host,port] := values | IO.eprintln "Usage: decompile-web [IPv4 PORT]"; return 2
  let some ip := Net.IPv4Addr.ofString host | IO.eprintln "Invalid IPv4 address"; return 2
  let some n := port.toNat? | IO.eprintln "Invalid port"; return 2
  unless n ≤ 65535 do IO.eprintln "Invalid port"; return 2
  let rpc := (← IO.getEnv "ETH_RPC_URL").getD "http://127.0.0.1:8545"
  let service ← Viewer.Service.new (Viewer.httpRpc rpc)
  let signatures ← Viewer.Signatures.load
  Async.block do
    let server ← Server.serve (.v4 ⟨ip,n.toUInt16⟩) (Server.Handler.ofFn (handle service signatures)) {maxConnections := 64, maxBodySize := 98306}
    IO.println s!"Lean EVM HTTP listening on {server.localAddr.get!}"
    (← IO.getStdout).flush
    server.waitShutdown
  return 0
