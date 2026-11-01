import Vive.Values.Foreign.SlotEffects
import Vive.Values.Native.CSignatures
import Vive.Values.Native.Emitter

/-! Render trusted foreign providers with the selected native worker calling convention. -/
namespace Vive.Values.Native

/-- Definition locals cannot capture the external function being called. -/
private def foreignLocalPrefix (symbol : String) : String := Id.run do
  let mut stem := "vv_foreign_"
  while symbol.startsWith stem do stem := stem ++ "_"
  return stem

def Emitter.foreignBody (e : Emitter) (name symbol : String) (records : List Record) : String := Id.run do
  let args := e.proc.decl.args.zipIdx
  let outputs := vacantParams args
  let stem := foreignLocalPrefix symbol
  let arg := fun (i : Nat) => stem ++ "arg" ++ toString i
  let out := fun (i : Nat) => stem ++ "out" ++ toString i
  let status := stem ++ "status"
  let shape := fun s => Foreign.param s (Foreign.recordOutput? records e.proc.decl s)
  let params := args.map fun (s, i) =>
    if s.ty.isByteView then
      "const " ++ e.layout.ctype s.ty ++ " " ++
        (if e.valueInputs.contains i then "" else "*") ++ arg i
    else e.layout.ctype s.ty ++ (if e.valueInputs.contains i then " " else " *restrict ") ++ arg i
  let signature := "static inline bool " ++ name ++ "(" ++
    HostABI.cParameters ((if e.layout.banks then ["struct vive_row *const *banks"] else []) ++ params) ++ ")"
  let temps := outputs.map fun (s, i) => "  " ++ foreignObjectType (shape s) symbol i ++ " " ++ out i ++ ";"
  let actuals := args.flatMap fun (s, i) =>
    if s.ty.isByteView then
      let view := arg i ++ (if e.valueInputs.contains i then "." else "->")
      [view ++ "data", view ++ "len"]
    else [if !s.live then "&" ++ out i else if e.valueInputs.contains i then arg i else "*" ++ arg i]
  let copies := fun ok => (Foreign.exitWrites e.proc.decl outputs ok).flatMap fun (s, i) =>
    match shape s with
    | .recordOut fields => fields.zipIdx.map fun (name,n) =>
      s!"    {arg i}->f{n} = {out i}.{foreignField name n};"
    | _ => ["    *" ++ arg i ++ " = " ++ out i ++ ";"]
  return signature ++ " {\n" ++ String.intercalate "\n"
    (["  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"] ++ temps ++
     (if e.fpEnvironment then ["  vv_ieee_control " ++ stem ++ "env = vv_ieee_save();"] else []) ++
     ["  bool " ++ status ++ " = " ++ symbol ++ "(" ++ String.intercalate ", " actuals ++ ");"] ++
     (if e.fpEnvironment then ["  vv_ieee_restore(" ++ stem ++ "env);"] else []) ++
     ["  if (" ++ status ++ ") {"] ++ copies true ++ ["  } else {"] ++
     copies false ++ ["  }", "  return " ++ status ++ ";", "}"])

end Vive.Values.Native
