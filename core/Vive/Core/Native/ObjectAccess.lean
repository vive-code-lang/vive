-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Object
import Vive.Core.Native.Operands

namespace Vive.Core.Native.Object

open Vive.C (Statement go)

/-- Walk array elements at run time. A padding byte is never published from
    a local object. Scalar memcpy also permits storage with byte effective type. -/
private partial def transfer (load : Bool) (shape : ObjectShape)
    (bytes value : String) (depth : Nat := 0) : String :=
  match shape with
  | .scalar _ =>
    let addr := s!"&({value})"
    let (dst,src) := if load then (addr,bytes) else (bytes,addr)
    s!"memcpy({dst}, {src}, sizeof({value}));"
  | .array n elem =>
    let i := s!"i{depth}"
    let item := transfer load elem s!"{bytes} + {i} * {elem.layout.size}" s!"{value}.data[{i}]" (depth + 1)
    s!"for (size_t {i} = 0; {i} < {n}; ++{i}) " ++ "{ " ++ item ++ " }"
  | .product _ fields =>
    String.intercalate " " ((fields.zip shape.layout.offsets).zipIdx.map fun ((field,off),i) =>
      transfer load field s!"{bytes} + {off}" s!"{value}.f{i}" depth)

def render (e : Emitter) (op : ObjectOp Nat Arg) (yes no : Nat) : Result Statement := do
  let r := e.place
  let a := e.arg
  let reject := fun (test : String) => "if (" ++ test ++ ") " ++ go no ++ " "
  match op with
  | .fill dst src n =>
    return s!"for (size_t i = 0; i < {n}; ++i) {r dst}.data[i] = {r src}; " ++ go yes
  | .view dst src off count _ =>
    let ty ← e.typeAt dst
    let .view _ elem := ty | throw "expected typed view"
    let t := e.layout.ctype elem
    let test := s!"{a off} > {r src}.len || {a count} > ({r src}.len - {a off}) / sizeof({t})" ++
      s!" || ({a count} && (uintptr_t)({r src}.data + {a off}) % alignof({t}))"
    let data := s!"({a count} ? {r src}.data + {a off} : {r src}.data)"
    return reject test ++ r dst ++ " = VV_LITERAL(" ++ e.layout.ctype ty ++ "){" ++ data ++ ", (size_t)" ++ a count ++ "}; " ++ go yes
  | .read dst src index shape =>
    let ty := e.layout.ctype (← e.typeAt dst)
    let validate := checks shape "value" "valid = false;" (raw := true)
    let start := s!"{r src}.data + {a index} * sizeof(value)"
    -- Expose independent loads so unused fields disappear without a stack copy.
    let flat := match shape with
      | .product _ fields => !fields.isEmpty && fields.all (· matches .scalar _)
      | _ => false
    let copy := if flat && validate.isEmpty then transfer true shape start "value" ++ " "
      else s!"memcpy(&value, {start}, sizeof(value)); "
    let checked : Statement := if validate.isEmpty then "" else
      "bool valid = true; " ++ String.intercalate " " validate ++ " " ++ reject "!valid"
    return reject s!"{a index} >= {r src}.len" ++ "{ " ++ ty ++ " value; " ++ copy ++
      checked ++ r dst ++ " = value; } " ++ go yes
  | .write dst index src shape =>
    let ty := e.layout.ctype (← e.typeAt src)
    let start := s!"{r dst}.data + {a index} * sizeof({ty})"
    -- A worker can narrow a local word. Materialize its declared object
    -- representation before taking its address.
    let store := if shape matches .scalar _ then
        "{ " ++ ty ++ " value = " ++ r src ++ "; " ++ transfer false shape start "value" ++ " }"
      else transfer false shape start (r src)
    return reject s!"{a index} >= {r dst}.len" ++ store ++ " " ++ go yes

end Vive.Core.Native.Object
