-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Source.Signature
import Vive.Source.Syntax
import Vive.Std.GrantSyntax

namespace Vive.Surface.Driver.FrameRequest
open Source Compiler

private def literal (ty : Core.Ty) (dest : String) : HostCall.Value → List String
  | .word rep w => [if ty == .word then "set" else "int.set",dest,toString (rep.decode w)]
  | .boolean value => ["bool-set",dest,toString value]
  | .fp _ bits => ["fp.from_bits",dest,toString bits.toNat]
  | _ => []

private def publish (ty : Core.Ty) (result place : String) : List String :=
  let op := match ty with
    | .word => "set"
    | .boolean => "bool-word"
    | .fp _ => "fp.bits"
    | _ => "int.bits"
  [op,result,place]

/-- Bind a checked scalar frame. The service has one raw word per
    observable place in formal order, live only on that place's exits. -/
def scalarMain (site : Line) (d : Core.Proc) (abi : HostCall) : Except String (String → Declaration) := do
  unless d.args.all (·.ty.isScalar) do
    throw "a fixed-input executable needs scalar arguments and results"
  let args := d.args.zipIdx
  let exposed := Std.HashSet.ofList ((abi.results.fields ++ abi.edits).map Prod.snd)
  let rows := args.filter (exposed.contains ·.2)
  let single := rows.length == 1
  let result := fun (i : Nat) => if single then "result" else s!"result{i}"
  let direct := fun (s : Core.Slot) (i : Nat) => !s.live && s.ty == .word && exposed.contains i
  let place := fun (s : Core.Slot) (i : Nat) => if direct s i then result i else s!"a{i}"
  let c := d.capabilities
  let exit := fun ok => d.withHostExit ok rows.length fun live =>
    let fields := rows.filter (live ·.1)
    let names := fields.map (result ·.2) ++ Std.GrantSyntax.grantWords (if ok then c.yes else c.no)
    let body := fields.filterMap fun (s,i) =>
      if direct s i then none else some (publish s.ty (result i) (place s i))
    (names,body ++ [["return",if ok then "ok" else "err"]])
  let (yes,success) := exit true
  let (no,refusal) := exit false
  let roles := (rows.map fun (_,i) => result i ++ "?:word") ++ Std.GrantSyntax.grantWords c.entry
  let header := Signature.words roles yes no ++ (if d.spawn? == some true then ["!{spawn}"] else [])
  let locals := args.filterMap fun (s,i) =>
    if direct s i then none else some (place s i ++ "?:" ++ s.ty.spelling)
  let inputs := ((args.filter (·.1.live)).zip abi.arguments).map fun ((s,i),a) =>
    literal s.ty (place s i) a.value
  let frame ← Signature.parse header
  let lines := fun (xs : List (List String)) => xs.toArray.map fun ws => {site with content := .text ws}
  let before := lines ((if locals.isEmpty then [] else ["locals" :: locals]) ++ inputs)
  let after := lines (success ++ [["refused:"]] ++ refusal)
  let actuals := args.map (fun (s,i) => place s i) ++ ["else","refused"]
  return fun target => {
    header := {site with content := .text (["proc","main"] ++ header)}
    procedure := some ⟨"main",frame,false⟩
    body := before.push {site with content := .text (["call",target] ++ actuals)} ++ after}

end Vive.Surface.Driver.FrameRequest
