-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Run
import Vive.Surface.Driver.Fingerprint

open Lean Vive Vive.Core

private structure Request where
  revision : String
  profile : String
  input : Nat
  mode : String
  deriving FromJson

private structure Receipt where
  key : Json
  outcome : Json
  revision : String

private def reply (status : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("status", toJson status) :: fields)

private def safeOp : Instr → Bool
  | .jump _ | .ret _ => true
  | .step op _ _ => (op matches .set .. | .bin .. | .cmp .. | .move .. | .drop .. | .call ..)
  | _ => false

private def wordOnly (p : CheckedProc) : Bool :=
  p.decl.params.isEmpty && p.decl.nativeLeaf.isNone &&
  p.decl.slots.all (·.ty == .word) && p.code.size ≤ 64 && p.code.all safeOp

private def candidate (c : Surface.Frame.Callable) : Json :=
  Json.mkObj [("path", toJson c.modulePath), ("line", toJson c.origin.number),
    ("column", toJson c.origin.column), ("header", toJson c.origin.words)]

private def capture (files : Source.Files) : Json :=
  -- Ordered entry and import edges are meaningful; avoid hash-map iteration order.
  let modules := files.sourceTexts.map fun (path, text) =>
    Json.arr #[toJson path, toJson text, toJson (files.dependencies.getD path [])]
  Json.arr #[toJson modules, toJson files.aliases]

private def admit (files : Source.Files) : Except String (Checked × Json) := do
  let [(path,text),_] := files.texts | throw "expected raw Core caller and one provider"
  unless files.frames.isEmpty && files.surfaceModules.isEmpty &&
      files.texts.all (fun (_,text) => text.utf8ByteSize ≤ 4096) do
    throw "outside the raw Core receipt profile"
  let scope ← files.callScope path
  unless scope.package.isNone do throw "package lookup is outside this receipt profile"
  let some selected := scope.find? "choose" | throw "choose is unavailable"
  let own := scope.own["choose"]?
  let imported := ({scope with own := {}} : Surface.Frame.Callables).find? "choose"
  let p ← Compiler.fromFiles files
  let linked ← p.reachable "run"
  let root ← linked.entry "run"
  let calls := root.code.toList.zipIdx.filterMap fun (op,pc) => match op with
    | .step (.call name types _ _) _ _ => some (pc,name,types)
    | _ => none
  let [(pc,callee,[])] := calls | throw "expected one concrete checked call from run"
  let some site := root.decl.body[pc]? | throw "the checked call has no source site"
  let some (authored,lineIndex) := (text.splitOn "\n").zipIdx.find? (fun (_,i) =>
      site.location == s!"{path}:{i+1}")
    | throw "the checked call has no authored location in the caller"
  unless root.decl.origin == path && root.decl.sourceName == "run" &&
      Source.tokens authored == ["call","choose","value","out","?"] do
    throw "the checked call is not the authored choose call"
  let target ← linked.procedure callee
  unless linked.procs.length == 2 && linked.procs.all wordOnly &&
      target.decl.sourceName == "choose" && selected.modulePath == some target.decl.origin &&
      target.decl.location == s!"{target.decl.origin}:{selected.origin.number}" do
    throw "outside the checked scalar decision profile"
  let checked := Json.mkObj [("caller", toJson path), ("spelling", "choose"),
    ("site", Json.mkObj [("line", toJson (lineIndex+1)),
      ("column", toJson (authored.length - authored.trimLeft.length + 1))]),
    ("selected", candidate selected), ("local", toJson (own.map candidate)),
    ("imported", toJson (imported.map candidate)),
    ("checkedOrigin", toJson target.decl.origin), ("checkedName", toJson callee),
    ("entry", toJson (target.decl.args.map fun s => (s.name,s.live))),
    ("ok", toJson target.decl.yes), ("err", toJson target.decl.no)]
  return (linked, checked)

private def inspect (path : System.FilePath) (req : Request) (old : Option Receipt) :
    IO (Json × Option Receipt) := do
  let fuel ← match req.profile with
    | "normal" => pure 256
    | "limited" => pure 32
    | _ => throw (IO.userError "expected normal or limited profile")
  unless ["full", "cold", "footprint"].contains req.mode do
    throw (IO.userError "expected full, cold, or footprint mode")
  unless req.input < 2^64 do throw (IO.userError "input exceeds word transport")
  let files ← Source.load path
  let snapshot := capture files
  let admission := admit files
  let latest ← Source.load path
  unless capture latest == snapshot do throw (IO.userError "input scope changed during admission")
  let (program, lookup) ← match admission with
    | .ok admitted => pure admitted
    | .error reason => return (reply "unsupported" [("reason", toJson reason)], old)
  let key := Json.arr #["decision-receipt/1", toJson Lean.versionString, "reference-no-proof",
    toJson req.profile, toJson req.input, lookup, snapshot]
  let present (status : String) (r : Receipt) :=
    reply status [("keyFingerprint", toJson (Surface.Driver.apiFingerprint r.key)),
      ("producer", toJson r.revision), ("observed", toJson req.revision),
      ("lookup", lookup), ("outcome", r.outcome)]
  if let some r := old then
    if req.mode != "cold" && (req.mode == "footprint" || r.revision == req.revision) && r.key == key then
      return (present "reused" r, old)
  let (result, _) ← IO.ofExcept (runHostObserved program "run" [.word req.input.toUInt64] fuel)
  if let some fault := result.fault then throw (IO.userError fault)
  let outcome := Json.mkObj [("ok", toJson result.ok),
    ("outputs", toJson (result.outputs.map fun (n,v) => (n,v.toNat)))]
  let receipt : Receipt := ⟨key,outcome,req.revision⟩
  return (present "computed" receipt, some receipt)

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "DecisionReceipt.lean CALLER (newline-delimited JSON on stdin)"; return 2
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut previous := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    try
      let req ← IO.ofExcept (Json.parse line >>= fromJson? (α := Request))
      let (result, updated) ← inspect file req previous
      previous := updated
      stdout.putStrLn result.compress
    catch e => stdout.putStrLn (reply "error" [("reason", toJson e.toString)]).compress
    stdout.flush
  return 0
