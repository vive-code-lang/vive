-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Fold
import Vive.Core.Reference.Library.WordVector.Comparison

/-! A difference in the resident owner's words ends the selected equality
    check early. Otherwise it compares the byte counts. -/
namespace Vive.Core.Reference.Library.PackedKey.Equal
open Machine

private def code (data size : String) : List Instr :=
  [.step (.set 2 (.lit 1)) 1 1,
   .step (.borrow 3 0 ⟨true,[0]⟩) 2 2,.step (.borrow 4 1 ⟨true,[0]⟩) 3 3,
   .step (.call data [] [3,4,2] []) 10 10,.step (.cmp .eq (.reg 2) (.lit 1)) 5 9,
   .step (.borrow 5 0 ⟨true,[1]⟩) 6 6,.step (.borrow 6 1 ⟨true,[1]⟩) 7 7,
   .step (.call size [] [5,6,2] []) 11 11,.step (.cmp .eq (.reg 2) (.lit 1)) 9 9,
   .ret true,.step (.endLoans [3,4]) 4 4,.step (.endLoans [5,6]) 8 8]

private def row (x y : Key) (v : UInt64) (a b c d : Option Value := none) : Slots :=
  ContentKey.pair x y v ++ #[a,b,c,d]
private def length_ (x : Key) := some (Value.reference (.word x.size))
private def count (x y : Key) : UInt64 := if x.size == y.size then 1 else 0

private theorem answer (x y : Key) : (if ContentKey.same x y then 1 else 0) =
    if x.data.same y.data then count x y else 0 := by
  change (if decide (x.size::x.data.cells.toList=y.size::y.data.cells.toList) then 1 else 0) = _
  simp only [OwnerKey.Key.same,decide_eq_true_eq,List.cons.injEq,count,beq_iff_eq]
  by_cases h : x.data.cells.toList=y.data.cells.toList <;> simp [h]

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} (x y : Key)
variable (a : Worker p (fun w => PLift (OwnerKey.Equal.Certificate w)))
variable (b : Worker p (fun w => PLift (Body w WordVector.Comparison.equal.code 2))) (c : Body q (code a.name b.name) 4)

include c in
private theorem done (v : UInt64) : Returns p pol 1 ⟨q,9,row x y v⟩ m true (ContentKey.pair x y v) m :=
  ⟨_,ret (c.site 9),rfl⟩

include c in
private theorem compareSize :
    Returns p pol 11 ⟨q,4,row x y 1⟩ m true (ContentKey.pair x y (count x y)) m := by
  let n := count x y
  let src (v : UInt64) := row x y v none none (length_ x) (length_ y)
  have free : runOp pol (src n) m (.endLoans [5,6])=.ok ⟨true,row x y n,m⟩ := rfl
  have flag : runOp pol (row x y n) m (.cmp .eq (.reg 2) (.lit 1))=.ok ⟨n==1,row x y n,m⟩ := rfl
  have check_ := step (p:=p) (n:=1) (c.site 8) flag
  simp only [ite_self] at check_
  have finish := (done x y a b c n).before ((step (c.site 11) free).trans check_)
  have sub := b.call (s:=src 1) (c.site 7) rfl (WordVector.Comparison.equal.compares b.cert.down x.size y.size 1)
    (Nat.le_refl _) rfl finish
  let mid := row x y 1 none none (length_ x)
  have first : runOp pol (row x y 1) m (.cmp .eq (.reg 2) (.lit 1))=.ok ⟨true,row x y 1,m⟩ := rfl
  have left : runOp pol (row x y 1) m (.borrow 5 0 ⟨true,[1]⟩)=.ok ⟨true,mid,m⟩ := rfl
  have right : runOp pol mid m (.borrow 6 1 ⟨true,[1]⟩)=.ok ⟨true,src 1,m⟩ := rfl
  exact sub.before ((step (c.site 4) first).trans ((step (c.site 5) left).trans (step (c.site 6) right)))

include c in
private theorem compare :
    Returns p pol (23+6*y.data.cells.size) (frame q (ContentKey.pair x y 1)) m true
      (ContentKey.pair x y (if ContentKey.same x y then 1 else 0)) m := by
  let v : UInt64 := if x.data.same y.data then 1 else 0
  let src (n : UInt64) := row x y n (some x.data.view) (some y.data.view)
  have next : Returns p pol 11 ⟨q,4,row x y v⟩ m true
      (ContentKey.pair x y (if ContentKey.same x y then 1 else 0)) m := by
    rw [answer]
    unfold v
    split
    · exact compareSize x y a b c
    · have miss : runOp pol (row x y 0) m (.cmp .eq (.reg 2) (.lit 1))=.ok ⟨false,row x y 0,m⟩ := rfl
      exact ((done x y a b c 0).before (step (c.site 4) miss)).extend (by omega)
  have free : runOp pol (src v) m (.endLoans [3,4])=.ok ⟨true,row x y v,m⟩ := rfl
  have sub := a.call (s:=src 1) (c.site 3) rfl (OwnerKey.Equal.Certificate.compares a.cert.down x.data y.data 1)
    (Nat.le_refl _) rfl (next.before (step (c.site 10) free))
  let mid := row x y 1 (some x.data.view)
  have init : runOp pol (row x y 1) m (.set 2 (.lit 1))=.ok ⟨true,row x y 1,m⟩ := rfl
  have left : runOp pol (row x y 1) m (.borrow 3 0 ⟨true,[0]⟩)=.ok ⟨true,mid,m⟩ := rfl
  have right : runOp pol mid m (.borrow 4 1 ⟨true,[0]⟩)=.ok ⟨true,src 1,m⟩ := rfl
  rw [frame,entry_vacant_locals c.vacant]
  exact (sub.before ((step (c.site 0) init).trans ((step (c.site 1) left).trans
    (step (c.site 2) right)))).extend (by omega)

instance : ContentKey.Operations Key where
  fold? := PackedKey.fold?
  equal? p q := do
    let a ← Worker.find? p q 3 OwnerKey.Equal.certify?
    let b ← Worker.find? p q 7 (fun w => body? w WordVector.Comparison.equal.code 2)
    let c ← body? q (code a.name b.name) 4
    return ⟨⟨23,6⟩,fun x y => compare x y a b c.down⟩

end Vive.Core.Reference.Library.PackedKey.Equal
