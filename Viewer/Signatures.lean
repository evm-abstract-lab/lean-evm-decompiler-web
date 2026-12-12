import Decompiler
import Lean.Data.Json

/-!
Optional local signature hints. The browser requests only observed selectors.
Keep the sorted tab-separated catalog as one byte array. A request visits
a logarithmic number of lines and verifies each candidate's Keccak prefix.
Neither the core output nor its replay depends on this catalog.
-/
namespace Viewer.Signatures
open Lean EvmSemantics

def selector (signature : String) : String :=
  "0x" ++ Hex.bytesToHex ((Crypto.Keccak.hash signature.toUTF8).extract 0 4)

def keys? (query : String) : Option (List String) := do
  let keys := query.splitOn ","
  guard (keys.length ≤ 64)
  for key in keys do
    guard (key.startsWith "0x" && key.utf8ByteSize == 10 &&
      (key.drop 2).toString.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')))
  return keys.eraseDups

private def lineEnd (catalog : ByteArray) (pos : Nat) : Nat := Id.run do
  for i in [pos:catalog.size] do
    if catalog[i]? == some 10 then return i
  return catalog.size

private def keyAt (catalog : ByteArray) (pos : Nat) : String :=
  (String.fromUTF8? (catalog.extract pos (pos+10))).getD ""

/-- Lower bound at a line boundary. Keep adjacent collisions together. -/
private def lower (catalog : ByteArray) (key : String) : Nat := Id.run do
  let mut lo := 0
  let mut hi := catalog.size
  for _ in [:catalog.size.log2+2] do
    if lo ≥ hi then break
    let mut start := (lo+hi)/2
    for _ in [:start-lo] do
      if catalog[start-1]? == some 10 then break
      start := start-1
    if keyAt catalog start < key then
      lo := min catalog.size (lineEnd catalog start + 1)
    else hi := start
  return lo

def candidates (catalog : ByteArray) (key : String) : List String := Id.run do
  let mut pos := lower catalog key
  let mut result := []
  -- Never turn a truncated collision set into an apparent unique match.
  for _ in [:16] do
    if pos ≥ catalog.size || keyAt catalog pos != key then return result.reverse
    let stop := lineEnd catalog pos
    let start := pos+11
    let validRow := catalog[pos+10]? == some 9 && stop > start && stop-start ≤ 512
    pos := stop+1
    unless validRow do continue
    let some text := String.fromUTF8? (catalog.extract start stop) | continue
    let sig := text.trimAscii.toString
    unless sig.toList.all (fun c => c.isAlphanum || "_$(),[]".toList.contains c) do continue
    if sig.endsWith ")" && sig.contains '(' && selector sig == key && !result.contains sig then
      result := sig::result
  return []

def resolve (catalog : ByteArray) (keys : List String) : Json :=
  Json.mkObj (keys.filterMap fun key =>
    match candidates catalog key with
    | [] => none
    | xs => some (key,toJson xs))

/-- Missing catalogs leave ABI inference fully functional. An explicit empty
    setting disables the default local lookup. No requests leave the host. -/
def load : IO ByteArray := do
  let file ← match ← IO.getEnv "EVM_SIGNATURES_FILE" with
    | some path => pure path
    | none => do
      let root := (← IO.getEnv "XDG_DATA_HOME").getD (((← IO.getEnv "HOME").getD "") ++ "/.local/share")
      pure (root ++ "/lean-evm-decompiler-web/PublicFunctionSignature.facts")
  if file.isEmpty || !(← System.FilePath.pathExists file) then return .empty
  try
    return ← IO.FS.readBinFile file
  catch _ =>
    IO.eprintln "Optional signature catalog could not be opened."
    return .empty

end Viewer.Signatures
