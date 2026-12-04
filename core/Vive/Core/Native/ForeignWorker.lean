import Vive.Core.Foreign.SlotEffects
import Vive.Core.Native.CSignatures
import Vive.Core.Native.Callback

/-! Render trusted foreign providers with the selected native worker calling convention. -/
namespace Vive.Core.Native

def Emitter.foreignBody (e : Emitter) (prototype symbol : String) (records : List Record) : String := Id.run do
  let args := e.proc.decl.args.zipIdx
  let outputs := vacantParams args
  let stem := foreignLocalPrefix symbol
  let arg := fun (i : Nat) => stem ++ toString i
  let out := fun (i : Nat) => stem ++ "out" ++ toString i
  let status := stem ++ "status"
  let cb := (e.proc.decl.callback.map fun (name,_) =>
    e.callbackAdapter name stem (arg 0)).getD {}
  let indirect := e.proc.decl.nativeLeaf matches some (.indirect _)
  let receiver := if e.valueInputs.contains 0 then arg 0 else "(*" ++ arg 0 ++ ")"
  let callee := if indirect then receiver ++ "->vtable->call_" ++ symbol else symbol
  let shape := fun (s : Slot) =>
    if indirect then Foreign.methodParam (s.ty,s.methodMode)
    else if Foreign.editsInput e.proc.decl s then .objectEdit s.ty
    else Foreign.param s (Foreign.recordOutput? records e.proc.decl s)
  let temps := outputs.map fun (s, i) => "  " ++ foreignObjectType (shape s) symbol i ++ " " ++ out i ++ ";"
  let actuals := args.flatMap fun (s, i) =>
    if i == 0 && indirect then [receiver ++ "->state"]
    else if i == 0 && !cb.arguments.isEmpty then cb.arguments
    else
      let view := arg i ++ (if e.valueInputs.contains i then "." else "->")
      let data := view ++ "data"
      let len := view ++ "len"
      match shape s with
      | .readBytes | .writeBytes | .objectSlice _ => [data,len]
      -- Empty byte-backed windows need not have an aligned base.
      | .objectView t => [s!"{len} ? ({objectName t} *){data} : NULL",len]
      | .objectEdit _ => [arg i]
      | _ => [if !s.live then "&" ++ out i else if e.valueInputs.contains i then arg i else "*" ++ arg i]
  let copies := fun ok => (Foreign.exitWrites e.proc.decl outputs ok).flatMap fun (s, i) =>
    match shape s with
    | .recordOut fields => fields.zipIdx.map fun (name,n) =>
      s!"    {arg i}->f{n} = {out i}.{foreignField name n};"
    | _ => ["    *" ++ arg i ++ " = " ++ out i ++ ";"]
  return cb.definition ++ prototype ++ " {\n" ++ String.intercalate "\n"
    (["  /* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"] ++ temps ++
     (if e.fpEnvironment then ["  vv_ieee_control " ++ stem ++ "env = vv_ieee_save();"] else []) ++
     cb.setup ++ ["  bool " ++ status ++ " = " ++ callee ++ "(" ++ String.intercalate ", " actuals ++ ");"] ++
     (if e.fpEnvironment then ["  vv_ieee_restore(" ++ stem ++ "env);"] else []) ++
     cb.fault ++ ["  if (" ++ status ++ ") {"] ++ copies true ++ ["  } else {"] ++
     copies false ++ ["  }", "  return " ++ status ++ ";", "}"])

end Vive.Core.Native
