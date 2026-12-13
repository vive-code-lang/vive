-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Provider
import Vive.Source.Procedure

namespace Vive.Surface.Export
open Core.Foreign

private def cType : CType → String
  | .native => ""
  | .scalar name => name
  | .pointer base ro => (if ro then "const " else "") ++ base ++ "*"

private def argument : CInput → Option String
  | .address _ => none
  | .arg => some "_"
  | .ptr base ro => some (cType (.pointer base ro))
  | .data base ro => some ("data:" ++ cType (.pointer base ro))
  | .lenptr base => some ("len:" ++ base ++ "*")
  | .cell ty seeded => some ((if seeded then "inout:" else "out:") ++ cType ty ++ "*")
  | .fnptr name => some ("fn:" ++ name)
  | .outMember base field => some ("out:" ++ base ++ "*." ++ field)

private def symbol (s : String) : String :=
  match HeaderRead.parse? s with
  | some (.size,n) => "sizeof(" ++ n ++ ")"
  | some (.alignment,n) => "alignof(" ++ n ++ ")"
  | some (.constant,n) => "const " ++ n
  | some (.address,n) => "address " ++ n
  | some (.defined,n) => "defined " ++ n
  | _ => s

private def parameters (args : List String) :=
  if args.isEmpty then "" else "(" ++ ", ".intercalate args ++ ")"

private def cCall (name : String) (abi : CCall) : String :=
  let head := (if abi.function?.isSome then "*" else "") ++ symbol name
  let hint := match abi.result,abi.function? with
    | .endAt view,_ => "(" ++ view ++ ")"
    | _,none | _,some .native => ""
    | _,some ty => "(" ++ cType ty ++ ")"
  head ++ parameters (abi.inputs.filterMap argument) ++ " " ++ abi.result.spelling ++ hint

/-- Write the checked target after the role header. Callback names may
    already have been relocated into the emitted module. -/
def foreignTarget? (d : Source.Declaration) : Option String := do
  let b ← d.foreignBinding.toOption
  let target ← match b.target with
    | .external name => match b.abi with
      | none => some (symbol name)
      | some spec => (Frontend.Provider.cCall spec).toOption.map (cCall name)
    | .region (.lend field extent) => some (if extent == "1" then field else field ++ " " ++ extent)
    | .region .construct => some "initialize"
    | .region op => some op.fields.1
    | _ => none
  let callback := b.callback.elim "" fun (name,args) => " via " ++ name ++ parameters args
  let effect := b.effect.elim "" fun (nowait,spec) => (if nowait then " nowait " else " effect ") ++ spec
  return target ++ callback ++ effect

end Vive.Surface.Export
