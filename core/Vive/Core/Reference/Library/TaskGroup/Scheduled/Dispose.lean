-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Team

/-! Track the retained handles through dispatch and dispose
    of the copies before returning or trying the fallback. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.Hosted (Driver)
open Dialogue (Env Method)
open Dialogue.Scheduled (Route Needs Summary return_ prior call)
open Vive.Memory (Interleave)
open Workers (Bindings First actual half)
variable {l : Workers.Linked prog p q} {u : Scope} {d : Driver σ}

variable {e : Env} {pool : Nat} {count : UInt64}
  (s : Team l) (h : Supplies l u.id d)

include s h

theorem Team.fallback (came : First u pool count i e)
    (done_ : ∀ xs, LaneLog l.lane.method u.id policy pool xs → post xs true (actual u pool count)) :
    Sees d p policy (.of (l.bindings.fallback i)) e post := by
  intro xs ok slots run
  rw [came.handles] at run ⊢
  rw [call l.method l.plain] at run
  obtain ⟨rfl,seen,log⟩ := s.pass.lane h.toAnswers run
  refine ⟨Workers.keepProfile seen,?_⟩
  change post (xs ++ []) true ((e.bind slots e.mem).slots _)
  rw [List.append_nil,came.bind.inputs]
  exact done_ xs log

theorem Team.dispose (came : First u pool count i e)
    (done_ : (if yes then post (retire u.id) true (actual u pool count) else
      ∀ xs, LaneLog l.lane.method u.id policy pool xs → post (retire u.id ++ xs) true (actual u pool count))) :
    Sees d p policy (.of (l.bindings.returned i yes)) e post := by
  intro xs ok slots run
  rw [came.dropToken,call l.dropToken.toMethod l.dropToken.ordinary] at run
  obtain ⟨rfl,seen,rfl⟩ := tokenRelease h.published l.dropToken s.methods.retire run
  refine ⟨Workers.releaseProfile seen,?_⟩
  intro xs ok slots run
  rw [came.bind.dropShare,call l.release.toMethod l.release.ordinary] at run
  obtain ⟨rfl,seen,rfl⟩ := released l.release s.methods.release h.release run
  refine ⟨Workers.releaseProfile seen,?_⟩
  cases yes
  · exact s.fallback h came.bind.bind done_
  · change post (retire u.id) true ((_ : Env).slots _)
    rw [came.bind.bind.inputs]
    exact done_

theorem Team.prepare (came : First u pool count 0 e)
    (done_ : ∀ e, First u pool count 2 e → Sees d p policy (fork l.bindings) e (prior post (retain u.id))) :
    Sees d p policy (divide l.bindings) e post := by
  intro xs ok slots run
  rw [came.copyShare] at run ⊢
  rw [call l.clone.toMethod l.clone.ordinary] at run
  obtain ⟨rfl,seen,rfl⟩ := retained l.clone s.methods.retain h.retain run
  refine ⟨Workers.retainProfile seen,?_⟩
  intro xs ok slots run
  rw [came.bind.copyToken] at run ⊢
  rw [call l.shareToken.toMethod l.shareToken.ordinary] at run
  obtain ⟨rfl,seen,rfl⟩ := tokenClone h.published l.shareToken s.methods.child run
  exact ⟨Workers.retainProfile seen,done_ _ came.bind.bind⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
