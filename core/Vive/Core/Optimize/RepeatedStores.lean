import Vive.Core.Optimize.WordUpdate

/-! Recognize a counted loop which stores one invariant word in consecutive fields. -/
namespace Vive.Core.RepeatedStores

/-- The cursor and count are independent loop-carried words. Each source
    order advances the same two values along its actual success edges. -/
inductive Updates (p : CheckedProc) (first second latch index count : Nat) (stride : UInt64) : Prop where
  | cursorFirst (cursor : WordUpdate.At p first index stride second no₁)
      (counter : WordUpdate.At p second count (-1) latch no₂)
  | countFirst (counter : WordUpdate.At p first count (-1) second no₁)
      (cursor : WordUpdate.At p second index stride latch no₂)

structure Loop (p : CheckedProc) (head : Nat) where
  view : Nat
  index : Nat
  count : Nat
  value : Arg
  layout : ByteLayout
  finish : Nat
  distinct : [view,index,count].Nodup
  invariant : value ≠ .reg index ∧ value ≠ .reg count
  steps : ∃ first second latch no,
    p.code[head]? = some (.step (.byteStore view (.reg index) value layout) first no) ∧
    Updates p first second latch index count layout.bytes.toUInt64 ∧
    p.code[latch]? = some (.step (.cmp .eq (.reg count) (.lit 0)) finish head)

private structure Step (p : CheckedProc) (pc : Nat) where
  op : Op
  yes : Nat
  no : Nat
  atPC : p.code[pc]? = some (.step op yes no)

@[inline] private def step? (p : CheckedProc) (pc : Nat) : Option (Step p pc) :=
  match h : p.code[pc]? with
  | some (.step op yes no) => some ⟨op,yes,no,h⟩
  | _ => none

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) := do
  let ⟨.byteStore view (.reg index) value layout, first, no, store⟩ ← step? p head | none
  let a ← WordUpdate.read? p first
  let b ← WordUpdate.read? p a.yes
  let ⟨.cmp .eq (.reg count) (.lit 0), finish, back, test⟩ ← step? p b.yes | none
  if independent : back = head ∧ [view,index,count].Nodup ∧ value ≠ .reg index ∧ value ≠ .reg count then
    let complete := fun (updates : Updates p first a.yes b.yes index count layout.bytes.toUInt64) =>
      (⟨view,index,count,value,layout,finish,independent.2.1,independent.2.2,
        first,a.yes,b.yes,no,store,updates,independent.1 ▸ test⟩ : Loop p head)
    if ab : a.slot = index ∧ a.delta = layout.bytes.toUInt64 ∧ b.slot = count ∧ b.delta = -1 then
      return complete (.cursorFirst (ab.1 ▸ ab.2.1 ▸ a.atPC) (ab.2.2.1 ▸ ab.2.2.2 ▸ b.atPC))
    if ba : a.slot = count ∧ a.delta = -1 ∧ b.slot = index ∧ b.delta = layout.bytes.toUInt64 then
      return complete (.countFirst (ba.1 ▸ ba.2.1 ▸ a.atPC) (ba.2.2.1 ▸ ba.2.2.2 ▸ b.atPC))
  none

end Vive.Core.RepeatedStores
