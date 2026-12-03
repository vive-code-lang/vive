-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Storage
import Vive.Core.Reference.Library.Body

/-! The selected vector finalizer pops and settles every live word,
    then releases the empty backing. No allocation is performed. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Dispose
open Machine

private def code : List Instr :=
  [.step (.take 0 1) 1 3,.step (.drop 1) 2 2,.jump 0,.step (.drop 0) 4 4,.ret true]
abbrev Certificate (q : CheckedProc) := Body q code 1
def certify? [DecidableEq Instr] (q : CheckedProc) := body? q code 1

def args (v : Buffer) := #[some v.owner]
def output : Slots := #[none]
private def slots (v : Buffer) := #[some v.owner,none]

private theorem pop {v : Buffer} (c : Certificate q) (nz : v.len ≠ 0) :
    run p policy q m (fuel+3) 0 (slots v) = run p policy q m fuel 0 (slots v.pop) := by
  let got := #[some v.pop.owner,word v.back]
  have take : runOp policy (slots v) m (.take 0 1) = .ok ⟨true,got,m⟩ := by
    rw [Buffer.take (v := v) (.inl rfl),if_neg nz]; rfl
  have drop : runOp policy got m (.drop 1) = .ok ⟨true,slots v.pop,m⟩ := by
    change Except.ok (Effect.mk true _ (release (.word v.back) m)) = _
    rw [release]; rfl
  exact (step (c.site 0) take).trans ((step (c.site 1) drop).trans (jump (c.site 2)))

private theorem loop (c : Certificate q) (v : Buffer) (len : v.len = n) :
    Returns p policy (3*n+3) ⟨q,0,slots v⟩ m true output (v.disposed m) := by
  induction n generalizing v with
  | zero =>
    have miss : runOp policy (slots v) m (.take 0 1) = .ok ⟨false,slots v,m⟩ := by
      rw [Buffer.take (v := v) (.inl rfl),if_pos len]
    let final : Slots := #[none,none]
    have drop : runOp policy (slots v) m (.drop 0) = .ok ⟨true,final,v.disposed m⟩ := Buffer.drop_op rfl
    exact ⟨final,(step (c.site 0) miss).trans ((step (c.site 3) drop).trans (ret (c.site 4))),rfl⟩
  | succ n ih =>
    have rest := ih v.pop (by simp [len])
    exact rest.before (pop c (by omega))

theorem Certificate.releases (c : Certificate q) (v : Buffer) :
    Returns p policy (3*v.len+3) (frame q (args v)) m true output (v.disposed m) := by
  rw [frame,entry_vacant_locals c.vacant]
  exact loop c v rfl
end Dispose

end Vive.Core.Reference.Library.WordVector
