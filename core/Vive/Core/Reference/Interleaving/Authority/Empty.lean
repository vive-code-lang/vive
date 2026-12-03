-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Model

/-! At an explicit fault the current grant context is empty. If each
    suspended caller also has an empty retained grant, unwinding preserves
    that representation at the root, including the closure of FIFO ends. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

abbrev bare := ({} : IR.Grants).model
variable {id : Nat}

private theorem absent {m : Language.Model D T X C G} (fit : Frame.Rep m g d none x) :
    d = none ∧ x = none := by cases fit; exact ⟨rfl,rfl⟩

theorem Held.absent (h : Held id d bare x g cursor) :
    d.2.1 = none ∧ d.2.2 = none ∧ x.2 = (none,none) := by
  obtain ⟨dp,xp⟩ := Authority.absent h.fit.2.1
  obtain ⟨dt,xt⟩ := Authority.absent h.fit.2.2
  exact ⟨dp,dt,Prod.ext xp xt⟩

private theorem join_bare (k : Standard.Cut) :
    Standard.rules.join k bare bare = some bare := by
  rcases k with ⟨_,pub,tx⟩
  cases pub <;> cases tx <;> rfl

theorem Held.unwind (current : Held id l bare x g cursor) (parked : Held id r bare y g cursor)
    (family : (model id).family k d l r) (valid : (model id).world g) :
    Held id d bare x g cursor := by
  obtain ⟨z,_,parent⟩ := current.rejoin parked family valid (join_bare k)
  have c := current.fit.1.2
  have p := parent.fit.1.2
  refine ⟨parent.empty,⟨⟨?_,⟨c.shape,p.subset,p.link,c.payload⟩⟩,?_⟩,parent.records⟩
  · rw [current.rows,← parent.rows]
    exact parent.fit.1.1
  · rw [current.absent.2.2,← parent.absent.2.2]
    exact parent.fit.2

end Vive.Core.Reference.Interleaving.Authority
