-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.State

/-!
# Copyable payloads in a marked body

Derive widths from the nominal declarations in field and case order.
A product concatenates its fields. An alternative has a tag and room for
the widest payload. Constructor padding is zero. Decoding a helper reply
selects its active case. Matched bindings refer to the corresponding
words of that reply, including through later field access and assignment.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Surface (TypeEnv Ty Site)

private def dispatch (tag : Atom) (ordinal : Nat) : List α → Action α
  | [] => missing "missing variant arm"
  | [x] => pure x
  | x :: rest => do
    if ← test ⟨.eq, tag, .literal ordinal.toUInt64⟩ then return x
    dispatch tag (ordinal+1) rest

structure Layout where
  width : Nat
  inspect : Site → List Atom → Action Unit

private def product (fields : List Layout) : Layout where
  width := (fields.map (·.width)).sum
  inspect := fun site values => do
    let mut rest := values
    for f in fields do
      f.inspect site (rest.take f.width)
      rest := rest.drop f.width

private def choice (arms : List Layout) : Layout where
  width := 1 + (arms.map (·.width)).foldl max 0
  inspect := fun site lanes => do
    let tag :: rest := lanes | missing "missing alternative tag"
    checked site (.natural 0 (arms.length-1).toUInt64) tag
    let arm ← dispatch tag 0 arms
    arm.inspect site (rest.take arm.width)
    for v in rest.drop arm.width do
      unless ← test ⟨.eq, v, .literal 0⟩ do leave site .guard .trap

private def describe (types : TypeEnv) (available : Nat) (ty : Ty) : Core.Result Layout := do
  if types.isScalar ty then
    let bounds ← domain types ty
    return ⟨1, fun site lanes => checked site bounds lanes[0]!⟩
  if let .result good bad := ty then
    return choice [← describe types available good, ← describe types available bad]
  match available with
  | 0 => throw s!"unsupported layout '{ty.spelling}'"
  | fewer+1 =>
    if types.isRecord ty then
      return product (← (types.fields ty).toList.mapM fun (_, t) => describe types fewer t)
    if types.isOutcome ty then
      let cases ← (types.alternatives ty).toList.mapM fun (_, ts) => do
        return product (← ts.toList.mapM fun t => describe types fewer t)
      return choice cases
    throw s!"unsupported layout '{ty.spelling}'"
termination_by (available, sizeOf ty)

/-- Along an acyclic layout path each nominal declaration is visited
at most once. A Result descends into its syntactic parameter types. -/
def layoutOf (types : TypeEnv) (ty : Ty) := describe types (types.records.size + types.sums.size) ty

private def layout (types : TypeEnv) (ty : Ty) := readResult (layoutOf types ty)

def width (types : TypeEnv) (ty : Ty) : Action Nat := Layout.width <$> layout types ty

def tagged (n tag : Nat) (payload : List Atom) :=
  .literal tag.toUInt64 :: payload ++ List.replicate (n - 1 - payload.length) (.literal 0)

def lanes (types : TypeEnv) (ty : Ty) : Datum → Action (List Atom)
  | .atom a => pure [a]
  | .packed _ values => pure values
  | .owner _ | .grant _ | .resident _ | .window .. => missing "requires copyable fields"
  | .result ok v => do
    let .result good bad := ty | missing "Result value in another layout"
    let fields ← lanes types (if ok then good else bad) v
    return tagged (← width types ty) (if ok then 0 else 1) fields

def decode (types : TypeEnv) (ty : Ty) (values : List Atom) : Action Datum := do
  let first :: rest := values | missing "missing physical payload"
  if let .result good bad := ty then
    if ← test ⟨.eq, first, .literal 0⟩ then
      return .result true (← decode types good (rest.take (← width types good)))
    else return .result false (← decode types bad (rest.take (← width types bad)))
  if types.isScalar ty then return .atom first
  return .packed ty values

def inspect (types : TypeEnv) (site : Site) (ty : Ty) (value : Datum) : Action Unit := do
  let shape ← layout types ty
  shape.inspect site (← lanes types ty value)

private def flatten (types : TypeEnv) (fields : List Ty) (values : List Datum) : Action (List Atom) := do
  unless fields.length == values.length do missing "field count differs from the declaration"
  return (← (fields.zip values).mapM fun (t, v) => lanes types t v).flatten

def record (types : TypeEnv) (ty : Ty) (values : List Datum) : Action Datum := do
  let parts := (types.fields ty).toList.map Prod.snd
  return .packed ty (← flatten types parts values)

def variant (types : TypeEnv) (ty : Ty) (tag : Nat) (values : List Datum) : Action Datum := do
  let some (_, fields) := (types.alternatives ty)[tag]? | missing "missing alternative"
  let args ← flatten types fields.toList values
  return .packed ty (tagged (← width types ty) tag args)

def activeCopy (c : Expression.Source) (site : Site) (cause : Cause) (value : Datum) : Action Datum := do
  let data ← match value with
    | .packed ty vs => decode c.types ty vs
    | other => pure other
  activeResult c site cause data

def unpack (types : TypeEnv) (fields : List Ty) (values : List Atom) : Action (List Datum) := do
  let mut rest := values
  let mut result := []
  for t in fields do
    let n ← width types t
    result := (← decode types t (rest.take n)) :: result
    rest := rest.drop n
  return result.reverse

def truth (d : Datum) : Action Bool := do
  test ⟨.eq, ← word d, .literal 1⟩

def arm (types : TypeEnv) : Datum → Action (String × List Datum)
  | bit@(.atom _) => do return (toString (← truth bit), [])
  | .result ok data => pure (if ok then "Ok" else "Err", [data])
  | .packed ty (tag :: fields) => do
    let (label, ts) ← dispatch tag 0 (types.alternatives ty).toList
    return (label, ← unpack types ts.toList fields)
  | _ => missing "expected an outcome"

private def position (types : TypeEnv) (ty : Ty) (name : String) : Action (Nat × Ty × Nat) := do
  let mut offset := 0
  for (label, t) in types.fields ty do
    let n ← width types t
    if name == label then return (offset, t, n)
    offset := offset+n
  missing s!"missing field '{name}'"

def field (types : TypeEnv) (name : String) : Datum → Action Datum
  | .packed ty fields => do
    let (offset, t, n) ← position types ty name
    decode types t ((fields.drop offset).take n)
  | .resident key => do
    let some r := (← current).residents.find? (·.key == key) | missing "missing resident"
    unless name == "value" && types.residents[r.ty.spelling]?.any (·.kind == .word) do
      missing "requires a projected word resident"
    return .atom (.deref r.value)
  | _ => missing "field access requires a record"

def setField (types : TypeEnv) (name : String) (root : Datum) (value : Datum) : Action Datum := do
  let .packed ty fields := root | missing "field update requires a record"
  let (offset, t, n) ← position types ty name
  return .packed ty (fields.take offset ++ (← lanes types t value) ++ fields.drop (offset+n))

end Vive.Compiler.Correspondence.Marked.Body
