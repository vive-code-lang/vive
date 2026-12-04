-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Paths
import ViveProofs.Ownership.Termination.Sparse

/-!
# Resuming a call whose termination is already established

A normalized callee can return an arbitrary outcome and
payload. The caller retains every independent position.
This covers native leaves under partial, nondeterministic
providers and callees certified by a separate loop rank.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

theorem sizeOfTurn (h : Turn g q i t j u) : u.size = t.size := by
  cases h with
  | jump | refused => rfl
  | op _ ran => exact run_size ran
  | reply => simp only [moveArgs_size,restoreArgs_size]

theorem Fits.unknownWrites (fit : Fits s t) (site : q.code[pc]? = some (.step op y n)) (turn : Turn g q pc t j u) :
    Fits (forget s op) u := by
  apply of_each (by simp [forget,fit.size,sizeOfTurn turn])
  intro i h
  rw [getElem!_pos (forget s op) i h]
  simp only [forget,Array.getElem_ofFn]
  split
  next kept => rw [turn.kept site kept]; exact fit.at_ i
  next => exact .any

def opaqueCall (known : Quiet g key) (site : q.code[pc]? = some (.step (.call key ts ids ws) y n)) : Branch g q pc s :=
  ⟨(edges q pc).map (·,forget s (.call key ts ids ws)),by simp [site],by
    intro _ _ name _ _ _ _ _ _ _ hit _ σ policy oracle
    cases Option.some.inj (hit.symm.trans site)
    exact known policy oracle _,by
    intro _ _ _ fit turn
    exact ⟨_,List.mem_map.mpr ⟨_,turn.present,rfl⟩,fit.unknownWrites site turn⟩⟩

end ViveProofs.Ownership.Termination.Propagation
