-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Inventory
import ViveProofs.Diagnostics.Editor.Broadcast.Owners
import ViveProofs.Diagnostics.Editor.Broadcast.Writes

/-! A production refresh consists of project loading, ordered validation, collection and stream writes. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

private theorem folded {f : Owner → Issues → IO (ForInStep Issues)} {xs : List Owner}
    (run : Returned (forIn xs seed f) u tab v) (one : ∀ x st, f x st = pure (.yield (merge st x))) :
    tab = xs.foldl merge seed ∧ u = v := by
  induction xs generalizing u seed with
  | nil => obtain ⟨rfl,rfl⟩ := given.mp run; exact ⟨rfl,rfl⟩
  | cons x more ih =>
    rw [List.forIn_cons,one,proceed] at run
    exact ih run

structure Round (old : Server) (out : IO.FS.Stream) (c : Option String) (u : IO.RealWorld) (final_ : Server) (v : IO.RealWorld) where
  project : Option Project
  loaded : IO.RealWorld
  targets : Set
  mid : Server
  checked : IO.RealWorld
  read : Returned (old.project.mapM (·.refresh old.texts c)) u project loaded
  revisited : Scan old c old.docs.toList ⟨{}, {old with project}⟩ loaded ⟨targets,mid⟩ checked
  finished : final_ = {mid with published := collect mid}
  stream : Writes final_ out old.published targets (destinations old.published final_ targets).toList checked v

/-- The refreshed project, each consecutive review, the resulting
    issue inventory and the corresponding sequence of stream writes. -/
theorem round {s : Server} (run : Returned (s.refresh out c) u final_ v) : Nonempty (Round s out c u final_ v) := by
  unfold Server.refresh at run
  obtain ⟨p,t,load,run⟩ := then_.mp run
  obtain ⟨⟨pub,mid⟩,w,updates,run⟩ := then_.mp run
  rw [Std.HashMap.forIn_eq_forIn_toList] at updates
  have stages : Scan s c s.docs.toList ⟨{}, {s with project := p}⟩ t ⟨pub,mid⟩ w := scan updates
  obtain ⟨issues,a,collect_,run⟩ := then_.mp run
  rw [Std.HashMap.forIn_eq_forIn_toList] at collect_
  have got : issues = collect mid ∧ w = a := by
    refine folded collect_ ?_
    rintro ⟨k,f⟩ tab
    simp only [merge,entries,proceed]
    cases f.diagnostic with
    | none => rfl
    | some pair =>
      obtain ⟨key,value⟩ := pair
      dsimp only
      split <;> rfl
  obtain ⟨rfl,rfl⟩ := got
  obtain ⟨⟨⟩,z,posted,run⟩ := then_.mp run
  obtain ⟨rfl,rfl⟩ := given.mp run
  rw [Std.HashSet.forIn_eq_forIn_toList] at posted
  refine ⟨⟨p,t,pub,mid,w,load,stages,rfl,?_⟩⟩
  have old : mid.published = s.published := stages.previous
  rw [←old]
  exact writes posted


end Broadcast

end ViveProofs.Diagnostics.Editor
