import Vive.Core.Foreign.SlotEffects
import Vive.Core.Native.CSignatures
import Vive.Core.Native.Emitter

/-! Render trusted foreign providers with the selected native worker calling convention. -/
namespace Vive.Core.Native

def Emitter.foreignBody (e : Emitter) (prototype symbol : String) (records : List Record) : String := Id.run do
  let args := e.proc.decl.args.zipIdx
  let outputs := vacantParams args
  let stem := foreignLocalPrefix symbol
  let arg := fun (i : Nat) => stem ++ toString i
  let out := fun (i : Nat) => stem ++ "out" ++ toString i
  let status := stem ++ "status"
  let shape := fun s => Foreign.param s (Foreign.recordOutput? records e.proc.decl s)
  let temps := outputs.map fun (s, i) => "  " ++ foreignObjectType (shape s) symbol i ++ " " ++ out i ++ ";"
  let actuals := args.flatMap fun (s, i) =>
    if s.ty.isByteView || (s.ty matches .slice _) then
      let view := arg i ++ (if e.valueInputs.contains i then "." else "->")
      [view ++ "data", view ++ "len"]
    else [if !s.live then "&" ++ out i else if e.valueInputs.contains i then arg i else "*" ++ arg i]
  let copies := fun ok => (Foreign.exitWrites e.proc.decl outputs ok).flatMap fun (s, i) =>
    match shape s with
    | .recordOut fields => fields.zipIdx.map fun (name,n) =>
      s!"    {arg i}->f{n} = {out i}.{foreignField name n};"
    | _ => ["    *" ++ arg i ++ " = " ++ out i ++ ";"]
  return prototype ++ " {\n" ++ String.intercalate "\n"
    (["  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"] ++ temps ++
     (if e.fpEnvironment then ["  vv_ieee_control " ++ stem ++ "env = vv_ieee_save();"] else []) ++
     ["  bool " ++ status ++ " = " ++ symbol ++ "(" ++ String.intercalate ", " actuals ++ ");"] ++
     (if e.fpEnvironment then ["  vv_ieee_restore(" ++ stem ++ "env);"] else []) ++
     ["  if (" ++ status ++ ") {"] ++ copies true ++ ["  } else {"] ++
     copies false ++ ["  }", "  return " ++ status ++ ";", "}"])

end Vive.Core.Native
