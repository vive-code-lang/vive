-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Object
import Vive.Core.Native.Operands

namespace Vive.Core.Native.Object

open Vive.C (Statement go)

/-- Pair each initialized member with its byte address. Skip padding and
    omit array traversals when the element requires no work. -/
private partial def members (scalar : Ty → String → String → String) (shape : ObjectShape)
    (bytes value : String) (depth : Nat := 0) : String :=
  match shape with
  | .scalar t => scalar t bytes value
  | .array n elem =>
    let i := s!"i{depth}"
    let item := members scalar elem s!"{bytes} + {i} * {elem.layout.size}" s!"{value}.data[{i}]" (depth + 1)
    if item.isEmpty then "" else s!"for (size_t {i} = 0; {i} < {n}; ++{i}) " ++ "{ " ++ item ++ " }"
  | .product _ fields =>
    let actions := (fields.zip shape.layout.offsets).zipIdx.map fun ((field,off),i) =>
      members scalar field s!"{bytes} + {off}" s!"{value}.f{i}" depth
    String.intercalate " " (actions.filter (!·.isEmpty))

private def transfer (load : Bool) (shape : ObjectShape) (bytes value : String) : String :=
  members (fun _ addr field =>
    let ptr := s!"&({field})"
    let (dst,src) := if load then (ptr,addr) else (addr,ptr)
    s!"memcpy({dst}, {src}, sizeof({field}));") shape bytes value

/-- A projection checks restricted siblings without copying unrelated fields.
    Scalar memcpy also permits storage with byte effective type. -/
private def inspect (e : Emitter) (shape : ObjectShape) (start : String) : String :=
  members (fun t addr _ =>
    let tests := checks (.scalar t) "value" "valid = false;" (raw := true)
    if tests.isEmpty then "" else
      "{ " ++ e.layout.ctype t ++ s!" value; memcpy(&value, {addr}, sizeof(value)); " ++
        String.intercalate " " tests ++ " }") shape start ""

private def validate (tests : String) (invalid : Statement) : Statement :=
  if tests.isEmpty then "" else "{ bool valid = true; " ++ tests ++ " " ++ invalid ++ "} "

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
  | .project dst src index field =>
    let .view _ elem ← e.typeAt src | throw "expected typed view"
    let ty := e.layout.ctype elem
    let target := e.layout.ctype (← e.typeAt dst)
    let start := s!"{r src}.data + {a index} * sizeof({ty})"
    return reject s!"{a index} >= {r src}.len" ++ validate (inspect e field.parent start) (reject "!valid") ++
      r dst ++ " = VV_LITERAL(" ++ target ++ "){" ++ start ++ s!" + {field.offset}, {field.count}" ++ "}; " ++ go yes
  | .read dst src index shape =>
    let ty := e.layout.ctype (← e.typeAt dst)
    let start := s!"{r src}.data + {a index} * sizeof(value)"
    let tests := checks shape "value" "valid = false;" (raw := true)
    -- Separate scalar loads let the native compiler discard unused fields.
    let flat := match shape with
      | .product _ fields => !fields.isEmpty && fields.all (· matches .scalar _)
      | _ => false
    let copy := if flat && tests.isEmpty then transfer true shape start "value" ++ " "
      else s!"memcpy(&value, {start}, sizeof(value)); "
    return reject s!"{a index} >= {r src}.len" ++ "{ " ++ ty ++ " value; " ++ copy ++
      validate (String.intercalate " " tests) (reject "!valid") ++ r dst ++ " = value; } " ++ go yes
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
