-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ByteScan
import Vive.Core.Optimize.Loops.WordPath

namespace Vive.Core.PackedPredicate

-- A mutable slot starts with unknown variation. It becomes available only
-- after the current lap has assigned it from inputs with known variations.
abbrev Changes := Std.TreeMap Nat (Option UInt64)

def Changes.delta (m : Changes) (i : Nat) := m.getD i (some 0)

def step (s : Changes) : Arg → Option UInt64
  | .lit _ => some 0
  | .reg i => s.delta i

structure Calculation where
  dst : Nat
  op : Bin
  left : Arg
  right : Arg

def Calculation.combine : Bin → Arg → Arg → UInt64 → UInt64 → Option UInt64
  | .add,_,_,x,y => some (x+y)
  | .mul,.lit k,_,_,y => some (k*y)
  | .mul,_,.lit k,x,_ => some (x*k)
  | .mul,_,_,x,y => if x = 0 ∧ y = 0 then some 0 else none
  | _,_,_,_,_ => none

def Calculation.delta? (c : Calculation) (s : Changes) := do
  let l ← step s c.left
  let r ← step s c.right
  Calculation.combine c.op c.left c.right l r

def derive (x : Changes) : List Calculation → Option Changes
  | [] => some x
  | c :: rest => do
    let d ← c.delta? x
    derive (x.insert c.dst (some d)) rest

structure Address where
  cursor : Nat
  setup : List Calculation
  offset : Arg
  layout : ByteLayout
  field : Nat
  masked : Nat

abbrev Address.bytes (a : Address) := a.layout.bytes

def Address.updated (a : Address) := a.field :: a.masked :: a.setup.map Calculation.dst

def Address.changes (a : Address) : Changes :=
  let slots := a.updated.foldl (fun (m : Changes) i => m.insert i none) {}
  slots.insert a.cursor (some 1)

structure Address.Valid (a : Address) : Prop where
  cursor : a.cursor ∉ a.updated
  exact : ∃ x, derive a.changes a.setup = some x ∧ step x a.offset = some a.bytes.toUInt64

def Address.check? (a : Address) (limit : Arg) : Option (PLift (a.Valid ∧ step a.changes limit = some 0)) := do
  if cur : a.cursor ∉ a.updated then
    let changes := a.changes
    if fixed : step changes limit = some 0 then
      match calc_ : derive changes a.setup with
      | some x =>
        if stride : step x a.offset = some a.bytes.toUInt64 then
          return ⟨⟨⟨cur,⟨x,calc_,stride⟩⟩,fixed⟩⟩
        none
      | none => none
    else none
  else none

structure Plan extends Address where
  valid : toAddress.Valid
  limit : Arg
  stable : step toAddress.changes limit = some 0
  view : Nat
  mask : UInt64
  test : ByteScan.Test UInt64
  found : Nat
  short : Nat
  finish : Nat

-- At least a cache line of input keeps narrow-field reductions in a vector
-- loop on host compilers that scalarize very short fixed loops.
def Plan.lanes (p : Plan) := 64 / p.layout.bytes

private def bumps (p : CheckedProc) (head cursor pc : Nat) : Bool := Id.run do
  let some bump := Loops.followJumps? p pc | return false
  let some next := ByteScan.bump? p cursor bump | return false
  return Loops.followJumps? p next == some head

private def takeTest? (p : CheckedProc) (head cursor finish : Nat) (limit : Arg)
    (setup : List Calculation) (view field : Nat) (offset : Arg) (layout : ByteLayout)
    (next short : Nat) : Option Plan := do
  guard (layout.bytes matches 2 | 4 | 8)
  let pc ← Loops.followJumps? p next
  -- A plain equality scan already has competing copy and search plans.
  let .step (.bin .band masked (.reg slot) (.lit mask)) next _ ← p.code[pc]? | none
  guard (slot == field)
  let (t,yes,no) ← ByteScan.testAt? p (← Loops.followJumps? p next) masked
  let .lit bound := t.bound | none
  let onTrue := bumps p head cursor no
  guard (onTrue != bumps p head cursor yes)
  let address : Address := ⟨cursor, setup, offset, layout, field, masked⟩
  let ⟨valid,fixed⟩ ← address.check? limit
  return ⟨address,valid,limit,fixed,view,mask,⟨t.cmp,bound,t.byteOnLeft,onTrue⟩,
    if onTrue then yes else no,short,finish⟩

/-- Count consecutive fields until a comparison exits. Only
    source-word calculations and a single checked read precede the test. -/
def plan? (p : CheckedProc) (head : Nat) : Option Plan := do
  let .step (.cmp .lt (.reg i) limit) start finish ← p.code[head]? | none
  let mut setup := #[]
  let mut pc := start
  for _ in [:p.code.size] do
    match p.code[pc]! with
    | .jump j => pc := j
    | .step (.bin op dst l r) next _ =>
      guard (op matches .add | .mul)
      setup := setup.push {dst, op, left := l, right := r}
      pc := next
    | .step (.byteLoad field view offset layout) next short =>
      return ← takeTest? p head i finish limit setup.toList view field offset layout next short
    | _ => none
  none

end Vive.Core.PackedPredicate
