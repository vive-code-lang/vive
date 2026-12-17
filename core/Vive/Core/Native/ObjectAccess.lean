-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Object
import Vive.Core.Native.Operands
import Vive.Core.Native.Scalar
import Vive.Core.Native.Instructions.Storage

namespace Vive.Core.Native.Object

open Vive.C (Statement go)
open RecordFields (ArrayPaths)

private def move (load : Bool) (addr field : String) : String :=
  let ptr := s!"&({field})"
  let (dst,src) := if load then (ptr,addr) else (addr,ptr)
  s!"memcpy({dst}, {src}, sizeof({field}));"

private inductive MemberAccess where
  | copy (load : Bool)
  | inspect (e : Emitter)

/-- Load each array as a block into a private snapshot, except for short
    projected arrays consumed by a typed store. Store each scalar member
    to preserve destination padding. -/
private partial def members (access : MemberAccess) (shape : ObjectShape)
    (bytes value : String) (depth : Nat := 0) (labels : C.Objects.Labels := .indexed)
    (selected : ArrayPaths := {}) (path : List Nat := []) : String :=
  match shape with
  | .scalar t => match access with
    | .copy load => move load bytes value
    | .inspect e =>
      let tests := (checks e.layout e.graph t "value" "valid = false;").run' {}
      if tests.isEmpty then "" else
        "{ " ++ e.layout.ctype t ++ s!" value; memcpy(&value, {bytes}, sizeof(value)); " ++
          String.intercalate " " tests ++ " }"
  | .array n elem =>
    let loadArrays := access matches .copy true
    let unroll := if loadArrays then selected.contains path else RecordFields.shortCopy n elem
    if loadArrays && !unroll then move true bytes value else
    if n == 1 then members access elem bytes s!"{value}.data[0]" depth labels.element else
    let i := s!"i{depth}"
    let item := members access elem s!"{bytes} + {i} * {elem.layout.size}" s!"{value}.data[{i}]" (depth + 1) labels.element
    let hint := if unroll then "VV_UNROLL_COPY() " else ""
    if item.isEmpty then "" else hint ++ s!"for (size_t {i} = 0; {i} < {n}; ++{i}) " ++ "{ " ++ item ++ " }"
  | .product _ fields => Id.run do
    let mut actions := ""
    let mut i := 0
    for field in fields, off in shape.layout.offsets do
      let action := if (access matches .inspect _) && field.plain then "" else
        members access field s!"{bytes} + {off}" s!"{value}.{labels.field i}"
          depth (labels.child i) selected (i :: path)
      unless action.isEmpty do
        if !actions.isEmpty then actions := actions.push ' '
        actions := actions ++ action
      i := i+1
    return actions

def transfer (labels : C.Objects.Labels) (load : Bool) (shape : ObjectShape)
    (bytes value : String) (selected : ArrayPaths := {}) : String :=
  members (.copy load) shape bytes value (labels := labels) (selected := selected)

/-- A projection checks restricted siblings without copying unrelated fields.
    Scalar memcpy also permits storage with byte effective type. -/
private def inspect (e : Emitter) (shape : ObjectShape) (start : String) : String :=
  members (.inspect e) shape start ""

private def validate (tests : String) (invalid : Statement) : Statement :=
  if tests.isEmpty then "" else "{ bool valid = true; " ++ tests ++ " " ++ invalid ++ "} "

private def privateSnapshot (e : Emitter) (dst : Nat) (index : Arg) : Bool :=
  dst >= e.argumentCount && !e.fieldHomes.contains dst &&
    (e.sharedInput? dst).isNone &&
    match index with
    | .lit _ => true
    | .reg i => !(e.fieldHomes[i]?.any (·.1 == dst))

/-- A mapped field can share a home. Only whole unpadded records are
    eligible in caller storage. Array arguments retain their fill loop. -/
def zero? (e : Emitter) (pc dst yes : Nat) : Option Statement := do
  guard (!e.fieldHomes.contains dst && e.zeroConstructions.get.contains pc)
  let ty := e.slots[dst]!.ty
  if dst < e.argumentCount then
    guard (ty matches .named ..)
    guard ((ObjectShape.byteLayoutOf e.graph.records ty).toOption.any Prod.snd)
  return s!"{e.place dst} = VV_ZERO({e.layout.ctype ty}); " ++ go yes

/-- Construct a zero field at its final address. The aggregate's SSA
    producer must be its only other use, with no storage alias. -/
def zeroField (e : Emitter) (pc i : Nat) : Bool := Id.run do
  unless i >= e.argumentCount && !e.fieldHomes.contains i &&
      (e.slots[i]!.ty matches .named .. | .array ..) do return false
  let some (.result site home true) := e.proc.graph.valueAt? pc i | return false
  return home == i && (e.proc.code[site]! matches .step (.pack ..) ..) &&
    e.zeroConstructions.get.contains site && e.operandCounts.get.any (fun ns => ns[i]! == 2) &&
    (e.layout.hostBinding e.slots[i]!.ty).isNone

/-- A successful read at limit - 1 bounds an upcoming traversal by limit.
    Follow its SSA definition, which is shared across copies and labels. -/
private def indexesExtent (e : Emitter) (pc : Nat) (index : Arg) : Bool := Id.run do
  if e.loops.facts.isEmpty then return false
  let .reg slot := index | return false
  let graph := e.proc.graph
  let some (.result at_ _ true) := graph.valueAt? pc slot | return false
  let .step (.bin .sub _ (.reg src) (.lit one)) .. := e.proc.code[at_]! | return false
  if one != 1 then return false
  let some extent := graph.valueAt? at_ src | return false
  return e.traversalLimits.get.contains extent

private def outside (e : Emitter) (pc view : Nat) (index : Arg) : String :=
  let at_ := e.arg index
  let limit := e.place view ++ ".len"
  if indexesExtent e pc index then
    let end_ := at_ ++ " + UINT64_C(1)"
    s!"{end_} == 0 || {end_} > {limit}"
  else s!"{at_} >= {limit}"

/-- Native loans refer to the original storage throughout their lifetime. -/
def lend (e : Emitter) (dst src : Nat) (n : LoanExtent) (yes : Nat) : Result Statement := do
  let ty ← e.typeAt dst
  let ptr := if ty.isExclusiveView then "uint8_t" else "const uint8_t"
  let owner := placeExpression (e.place src) ⟨(← e.typeAt src) matches .ref _, []⟩
  let (data,count) := match n with
    | .place _ => (s!"&({owner})","1")
    | .fixed k _ =>
      -- GCC can miss writes at nonzero offsets from a member pointer across calls.
      -- Count bytes from the enclosing object, using the C compiler's field offset.
      let start := if ty.isExclusiveView then
          match e.fieldHomes[src]? with
          | some (root,path) =>
            let field := ((e.labels root).descend "" path).drop 1
            s!"&({e.place root}) + offsetof({e.layout.ctype e.slots[root]!.ty}, {field}.data)"
          | none => s!"&({owner})"
        else s!"&({owner}.data)"
      (start,toString k)
    | .slice | .buffer _ => (owner ++ ".data",owner ++ ".len")
  return e.place dst ++ " = VV_LITERAL(" ++ e.layout.ctype ty ++ "){(" ++ ptr ++ " *)" ++ data ++ ", " ++ count ++ "}; " ++ go yes

def render (e : Emitter) (pc : Nat) (op : ObjectOp Nat Arg) (yes no : Nat) : Result Statement := do
  let r := e.place
  let a := e.arg
  let array := fun i => r i ++ ".f0"
  let moveCells := fun (dst src : String) => if dst == src then "" else s!"memcpy({dst}.data, {src}.data, sizeof({dst}.data)); "
  let reject := fun (test : String) => "if (" ++ test ++ ") " ++ go no ++ " "
  match op with
  | .reborrow dst src =>
    let t := e.layout.ctype (← e.typeAt dst)
    let ty ← e.typeAt src
    let value ← if t == e.layout.ctype ty then pure (r src)
      else if ty.sliceElement?.isSome then pure ((← e.indexedStore src).unreadView t)
      else pure ("VV_LITERAL(" ++ t ++ "){" ++ r src ++ ".data, " ++ r src ++ ".len}")
    return r dst ++ " = " ++ value ++ "; " ++ go yes
  | .beginPrefix dst _ => return s!"{r dst}.len = 0; " ++ go yes
  | .openPrefix dst src n => return moveCells (array dst) (r src) ++ s!"{r dst}.len = {n}; " ++ go yes
  | .pushPrefix home item count =>
    let cell := s!"{array home}.data[{r home}.len++]"
    return reject s!"{r home}.len >= {count}" ++ e.layout.transfer (← e.typeAt item) cell (r item) ++ " " ++ go yes
  | .popPrefix home item =>
    let cell := s!"{array home}.data[--{r home}.len]"
    return reject s!"{r home}.len == 0" ++ e.layout.transfer (← e.typeAt item) (r item) cell ++ " " ++ go yes
  | .closePrefix dst src n =>
    return reject s!"{r src}.len != {n}" ++ moveCells (r dst) (array src) ++ go yes
  | .fill dst src n =>
    if e.writtenPrefixes.get.contains pc then return go yes
    if let some init := zero? e pc dst yes then return init
    return s!"for (size_t i = 0; i < {n}; ++i) {r dst}.data[i] = {r src}; " ++ go yes
  | .view dst src off count opening =>
    let ty ← e.typeAt dst
    let .view _ elem ← e.typeAt (if opening.mode == .toBytes then src else dst) | throw "expected typed view"
    let t := e.layout.ctype elem
    let bound := s!"{a off} > {r src}.len || {a count} > ({r src}.len - {a off})"
    let test := match opening.mode with
      | .toBytes => bound ++ s!" || {a count} > SIZE_MAX / sizeof({t})"
      | .same => bound
      | .fromBytes => bound ++ s!" / sizeof({t}) || ({a count} && (uintptr_t)({r src}.data + {a off}) % alignof({t}))"
    let start := if opening.byElement then s!"{a off} * sizeof({t})" else a off
    let data := s!"({a count} ? {r src}.data + {start} : {r src}.data)"
    let length := if opening.mode == .toBytes then s!"{a count} * sizeof({t})" else a count
    return reject test ++ r dst ++ " = VV_LITERAL(" ++ e.layout.ctype ty ++ "){" ++ data ++ ", (size_t)" ++ length ++ "}; " ++ go yes
  | .project dst src index field =>
    let .view _ elem ← e.typeAt src | throw "expected typed view"
    let ty := e.layout.ctype elem
    let target := e.layout.ctype (← e.typeAt dst)
    let start := s!"{r src}.data + {a index} * sizeof({ty})"
    return reject (outside e pc src index) ++ validate (inspect e field.parent start) (reject "!valid") ++
      r dst ++ " = VV_LITERAL(" ++ target ++ "){" ++ start ++ s!" + {field.offset}, {field.count}" ++ "}; " ++ go yes
  | .read dst src index shape =>
    let t ← e.typeAt dst
    let ty := e.layout.ctype t
    let bounds := reject (outside e pc src index)
    let labels := e.labels dst
    let tests := (checks e.layout e.graph t "value" "valid = false;").run' {}
    -- Separate field loads let the native compiler discard unused fields.
    let selected := if shape matches .scalar _ then {} else e.transferReads.get.getD pc {}
    let byField := ((shape matches .product _ (_ :: _)) || selected.contains []) && tests.isEmpty
    -- A private snapshot can receive all members directly after the index
    -- check, unless one of the writes could change the index itself.
    if byField && privateSnapshot e dst index then
      let start := s!"{r src}.data + {a index} * sizeof({ty})"
      let copy := transfer labels true shape start "(*value)" selected
      return bounds ++ "{ " ++ ty ++ " *value = &" ++ r dst ++ "; " ++ copy ++ " } " ++ go yes
    let start := s!"{r src}.data + {a index} * sizeof(value)"
    let flat := match shape with
      | .product _ fields => !fields.isEmpty && fields.all (· matches .scalar _)
      | _ => false
    let copy := if flat && tests.isEmpty then transfer labels true shape start "value" ++ " "
      else s!"memcpy(&value, {start}, sizeof(value)); "
    return bounds ++ "{ " ++ ty ++ " value; " ++ copy ++
      validate (String.intercalate " " tests) (reject "!valid") ++ r dst ++ " = value; } " ++ go yes
  | .write dst index src shape =>
    let ty := e.layout.ctype (← e.typeAt src)
    let start := s!"{r dst}.data + {a index} * sizeof({ty})"
    -- A worker can narrow a local word. Materialize its declared object
    -- representation before taking its address.
    let store := if shape matches .scalar _ then
        "{ " ++ ty ++ " value = " ++ r src ++ "; " ++ transfer (e.labels src) false shape start "value" ++ " }"
      else transfer (e.labels src) false shape start (r src)
    return reject (outside e pc dst index) ++ store ++ " " ++ go yes

end Vive.Core.Native.Object
