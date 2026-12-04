-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Borrowed.Layout

/-! Verify the internal C worker implementing a borrowed callback. The empty-slice path exits before borrowing a cell. The other path takes the address of the array’s actual first element, dereferences the loan, reads both record fields and performs the source word arithmetic. -/
namespace Vive.C.Callback.Borrowed

open Workers (Term Path)
open Core.Reference.Library.BorrowedCallback (Kind Packet Weights returns)

def cells (k : Kind) (present : Bool) : Workers.Symbols :=
  match k with
  | .read => [.word (.cell 1)]
  | .weigh => [.word (.cell 1),.bytes 0,if present then .word (.cell 2) else .vacant]

def prediction (k : Kind) (present : Bool) : Option Term :=
  match k with
  | .read => some (.cell 0)
  | .weigh => if present then some (.plus (.cell 0) (.times (.cell 1) (.cell 2))) else none

def path (l : Port k u sym s t) (has : Bool) : Path :=
  let bias := Term.cell 0
  let args := cells k has
  let val := prediction k has
  let test := if k = .read then none else some (Workers.Test.mk .le (.length 0) (.word 0) (!has))
  ⟨t.worker,l.names.inner k,frame bias args,test,none,⟨.ofBool val.isSome,frame bias args val⟩⟩

def Handler (l : Port k u sym s t) := (path l true).check (Workers.program u) ∧ (path l false).check (Workers.program u)
instance : Decidable (Handler l) := by unfold Handler; infer_instance

private theorem nonzero (v : Subarray UInt64) (ok : v.size < 2^64) :
    decide ((bytes v).len ≤ 0) = !v[0]?.isSome := by
  have cast : (bytes v).len.toNat = v.size := Nat.mod_eq_of_lt ok
  by_cases has : 0 < v.size
  · have cmp : ¬ (bytes v).len ≤ 0 := by rw [UInt64.le_iff_toNat_le,cast,UInt64.toNat_zero]; omega
    rw [getElem?_pos v 0 has]
    simp [cmp]
  · have cmp : (bytes v).len ≤ 0 := by rw [UInt64.le_iff_toNat_le,cast,UInt64.toNat_zero]; omega
    rw [getElem?_neg v 0 has]
    simp [cmp]

variable {l : Port k u sym s t} (h : Handler l) (enough : Enough u n)
include h enough

theorem Handler.exec (v : Packet k) (valid : Bounded k v) (bias : UInt64) :
    let expected := returns bias k v
    Workers.invoke u Workers.pure_ n t.worker (l.names.inner k) (frame bias (fields k v)) =
      some ⟨⟨.ofBool expected.isSome,frame bias (fields k v) expected⟩,[]⟩ := by
  cases k with
  | read =>
    let c := path l true
    exact c.exec h.1 (e := Workers.point ⟨none,0⟩ [bias,leading v]) (by simp [Workers.Valid,c,path])
      (by simp [Workers.Supplies,c,path]) enough
  | weigh =>
    let present := v.data[0]?.isSome
    let c := path l present
    have check : c.check (Workers.program u) := by
      unfold c
      cases present <;> first | exact h.1 | exact h.2
    let env := Workers.point (bytes v.data) [bias,v.key,v.data[0]?.getD 0]
    have ok : Workers.Valid env c.side := by
      intro test eq
      cases eq
      exact nonzero v.data valid
    have ran := c.exec check ok (host := Workers.pure_) (by simp [Workers.Supplies,c,path]) enough
    simp only [fields,returns]
    unfold env c present at ran
    cases e : v.data[0]? <;> rw [e] at ran <;> exact ran

theorem Handler.returned (v : Packet k) (valid : Bounded k v) (bias : UInt64) :
    machine u n t.worker (inputs k v) bias = some (response (returns bias k v),bias) :=
  l.invoke valid (h.exec enough v valid bias)

end Vive.C.Callback.Borrowed
