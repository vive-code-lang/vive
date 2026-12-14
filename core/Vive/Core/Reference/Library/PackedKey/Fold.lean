-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ContentKey.Operations
import Vive.Core.Reference.Library.Call

/-! Fold the owner's words and then the byte count, through the selected
    record projections. Each temporary loan ends before return. -/
namespace Vive.Core.Reference.Library.PackedKey
open Machine
private def scalar : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.bin .xor 1 (.reg 1) (.reg 2)) 2 2,
   .step (.bin .mul 1 (.reg 1) (.lit 1099511628211)) 3 3,.ret true]

private def arg (x s : UInt64) := #[some (.reference (.word x) : Value),word s]

private theorem append_ (c : Body q scalar 1) (x s : UInt64) :
    Returns p pol 4 (frame q (arg x s)) m true (arg x (Digest.update s x)) m := by
  let row (a : UInt64) := arg x a ++ #[word x]
  rw [frame,entry_vacant_locals c.vacant]
  refine ⟨row (Digest.update s x),?_,rfl⟩
  calc
    _ = run p pol q m 3 1 (row s) := step (ok:=true) (c.site 0) rfl
    _ = run p pol q m 2 2 (row (s ^^^ x)) := step (ok:=true) (c.site 1) rfl
    _ = run p pol q m 1 3 (row (Digest.update s x)) := step (ok:=true) (c.site 2) rfl
    _ = _ := ret (c.site 3)

private def traversal (a b : String) : List Instr :=
  [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,.step (.call a [] [2,1] []) 5 5,
   .step (.borrow 3 0 ⟨true,[1]⟩) 3 3,.step (.call b [] [3,1] []) 6 6,.ret true,
   .step (.endLoans [2]) 2 2,.step (.endLoans [3]) 4 4]

variable {p : Checked} {q : CheckedProc}
private theorem folds (a : Worker p (fun w => PLift (OwnerKey.Fold.Certificate w)))
    (b : Worker p (fun w => PLift (Body w scalar 1))) (c : Body q (traversal a.name b.name) 2)
    (k : Key) (s : UInt64) :
    Returns p pol (17+5*k.data.cells.size) (frame q (ContentKey.args k s)) m true
      (ContentKey.args k (ContentKey.fold k s)) m := by
  let first := k.data.fold s
  let last := Digest.update first k.size
  let data := some k.data.view
  let size := some (Value.reference (.word k.size))
  let row (u : UInt64) (w n : Option Value) := #[some (ContentKey.view k),word u,w,n]
  let dst := ContentKey.args k last
  have end_ : Returns p pol 1 ⟨q,4,row last none none⟩ m true dst m :=
    ⟨_,ret (c.site 4),rfl⟩
  have dropSize : runOp pol (row last none size) m (.endLoans [3]) =
      .ok ⟨true,row last none none,m⟩ := rfl
  have tail_ := b.call (s:=row first none size) (c.site 3) rfl (append_ b.cert.down k.size first)
    (Nat.le_refl _) rfl (end_.before (step (c.site 6) dropSize))
  have borrowSize : runOp pol (row first none none) m (.borrow 3 0 ⟨true,[1]⟩) =
      .ok ⟨true,row first none size,m⟩ := rfl
  have dropData : runOp pol (row first data none) m (.endLoans [2]) =
      .ok ⟨true,row first none none,m⟩ := rfl
  have next := tail_.before ((step (c.site 5) dropData).trans (step (c.site 2) borrowSize))
  have head := a.call (s:=row s data none) (c.site 1) rfl (OwnerKey.Fold.Certificate.folds a.cert.down k.data s)
    (Nat.le_refl _) rfl next
  have borrowData : runOp pol (row s none none) m (.borrow 2 0 ⟨true,[0]⟩) =
      .ok ⟨true,row s data none,m⟩ := rfl
  rw [frame,entry_vacant_locals c.vacant]
  exact (head.before (step (c.site 0) borrowData)).extend (by omega)

def fold? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (ContentKey.Folding Key p q) := do
  let a ← Worker.find? p q 1 OwnerKey.Fold.certify?
  let b ← Worker.find? p q 3 (fun w => body? w scalar 1)
  let c ← body? q (traversal a.name b.name) 2
  return ⟨⟨17,5⟩,folds a b c.down⟩

end Vive.Core.Reference.Library.PackedKey
