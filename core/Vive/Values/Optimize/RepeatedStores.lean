import Vive.Values.Optimize.WordUpdate

/-! Recognize a counted loop which stores one invariant word in consecutive fields. -/
namespace Vive.Values.RepeatedStores

structure Loop (p : CheckedProc) (head : Nat) where
  view : Nat
  index : Nat
  count : Nat
  value : Arg
  layout : ByteLayout
  finish : Nat
  distinct : [view,index,count].Nodup
  invariant : value ≠ .reg index ∧ value ≠ .reg count
  steps : ∃ inc dec latch storeNo incNo decNo,
    p.code[head]? = some (.step (.byteStore view (.reg index) value layout) inc storeNo) ∧
    WordUpdate.At p inc index layout.bytes.toUInt64 dec incNo ∧
    WordUpdate.At p dec count (-1) latch decNo ∧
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
  let ⟨.byteStore view (.reg index) value layout, inc, storeNo, store⟩ ← step? p head | none
  let bump ← WordUpdate.read? p inc
  let down ← WordUpdate.read? p bump.yes
  let ⟨.cmp .eq c zero, finish, back, test⟩ ← step? p down.yes | none
  if shape : bump.slot = index ∧ bump.delta = layout.bytes.toUInt64 ∧ down.delta = -1 ∧
      c = .reg down.slot ∧ zero = .lit 0 ∧ back = head then
    if independent : [view,index,down.slot].Nodup ∧ value ≠ .reg index ∧ value ≠ .reg down.slot then
      return ⟨view,index,down.slot,value,layout,finish,independent.1,independent.2,by
        obtain ⟨slot,stride,minusOne,rfl,rfl,rfl⟩ := shape
        exact ⟨inc,bump.yes,down.yes,storeNo,bump.no,down.no,store,
          slot ▸ stride ▸ bump.atPC,minusOne ▸ down.atPC,test⟩⟩
    else none
  else none

end Vive.Values.RepeatedStores
