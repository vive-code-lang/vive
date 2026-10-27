import Vive.Values.IR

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
    p.code[inc]? = some (.step (.bin .add index (.reg index) (.lit layout.bytes.toUInt64)) dec incNo) ∧
    p.code[dec]? = some (.step (.bin .sub count (.reg count) (.lit 1)) latch decNo) ∧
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
  let ⟨.bin .add dst a stride, dec, incNo, bump⟩ ← step? p inc | none
  let ⟨.bin .sub count b one, latch, decNo, down⟩ ← step? p dec | none
  let ⟨.cmp .eq c zero, finish, back, test⟩ ← step? p latch | none
  if shape : dst = index ∧ a = .reg index ∧ stride = .lit layout.bytes.toUInt64 ∧
      b = .reg count ∧ one = .lit 1 ∧ c = .reg count ∧ zero = .lit 0 ∧ back = head then
    if independent : [view,index,count].Nodup ∧ value ≠ .reg index ∧ value ≠ .reg count then
      return ⟨view,index,count,value,layout,finish,independent.1,independent.2,by
        rcases shape with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
        exact ⟨inc,dec,latch,storeNo,incNo,decNo,store,bump,down,test⟩⟩
    else none
  else none

end Vive.Values.RepeatedStores
