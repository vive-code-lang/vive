-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Evaluation

/-! Identify operations whose values and control flow depend only
    on their local operands. Their actual effects can be replayed
    on any memory snapshot, leaving that snapshot intact. -/
namespace Vive.Core.Reference.Interleaving.CallTree

def portable : Op → Bool
  | .set .. | .bin .. | .cmp .. | .select .. | .move .. | .inject .. | .pack .. | .unpack .. |
    .len .. | .capacity .. | .put .. | .take .. | .borrow .. | .endLoans .. => true
  | _ => false

def onto (m : Memory) (out : Effect) := {out with mem := m}

private theorem mapBind (x : Result α) (f : α → Result Effect) :
    (x >>= f).map (onto m) = (x >>= fun a => (f a).map (onto m)) := by
  cases x <;> rfl

private theorem mapPure (x : Effect) : (pure x : Result Effect).map (onto m) = pure (onto m x) := rfl

private theorem copied {op : Op} (good : portable op) :
    (runOp policy slots m op).map (onto n) = runOp policy slots n op := by
  cases op <;> try contradiction
  all_goals
    simp only [runOp,mapBind,mapPure,onto]
  all_goals
    congr 1
    funext x
    split <;> first | rfl | simp only [mapBind,mapPure,onto]

theorem Change.portable (ok_ : portable op) (raw : Change policy d s m op out) :
    runOp policy s n op = .ok (onto n out) := by
  cases raw with
  | value run => rw [←copied (m := m) ok_,run]; rfl
  | denied gate => cases op <;> contradiction
  | scheduled seen _ => cases seen <;> contradiction

theorem fork_at (ran : Parallel.site q pc = .ok fork) : ∃ y n, q.code[pc]? = some (.step .joinStart y n) := by
  unfold Parallel.site at ran
  split at ran
  · rename_i site; exact ⟨_,_,site⟩
  · contradiction

end Vive.Core.Reference.Interleaving.CallTree
