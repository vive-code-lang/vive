-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Reachable
import ViveProofs.Concurrency.Confluence.Graph

namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open Confluence (Thread thread job)
open Scheduler (Task Activation)

export ViveProofs.Concurrency.Confluence (Known accepts inventory visits)

theorem known (tree : Hosted.Visits src p names policy q args t) :
    Clean (job t) ∧ ∀ a ∈ leaves (job t), Known p names a := by
  induction tree with
  | active h =>
    refine ⟨True.intro,?_⟩
    intro a member
    cases List.mem_singleton.mp member
    exact ⟨h.site.known,h.inside⟩
  | done => simp [Clean,job,leaves]
  | joining _ _ _ _ _ _ l r =>
    exact ⟨⟨l.1,r.1⟩,fun a h => (List.mem_append.mp h).elim (l.2 a) (r.2 a)⟩

def Source.entry (p : Checked) (cfg : Vive.Runtime.Service.RunOptions) (policy : RunPolicy)
    (q : CheckedProc) (args : Slots) (m : Memory) : Source :=
  ⟨p,cfg,policy,(Runnable.boot q args m).1,(Runnable.boot q args m).2⟩

theorem locate (h : x ∈ leaves (job t)) : ∃ path a, Hosted.focus path t = some a ∧ thread a = x := by
  induction t with
  | active => exact ⟨[],_,rfl,(List.mem_singleton.mp h).symm⟩
  | returned => simp [job,leaves] at h
  | joining _ _ _ l r il ir =>
    rcases List.mem_append.mp h with left | right
    · obtain ⟨path,_,on,rfl⟩ := il left; exact ⟨false::path,_,on,rfl⟩
    · obtain ⟨path,_,on,rfl⟩ := ir right; exact ⟨true::path,_,on,rfl⟩

theorem present (h : Hosted.focus path t = some a) : thread a ∈ leaves (job t) := by
  induction path generalizing t with
  | nil => cases t <;> cases h; exact List.mem_cons_self
  | cons side _ ih =>
    cases t <;> cases side <;> try contradiction
    · exact List.mem_append_left _ (ih h)
    · exact List.mem_append_right _ (ih h)

def Pairs (test : Thread → Thread → Prop) (t : Task) :=
  ∀ {xs ys a b}, Hosted.focus xs t = some a → Hosted.focus ys t = some b → xs ≠ ys → test (thread a) (thread b)

theorem pairs (ok : Pairs (fun a b => Commute f a b m) t) : Independent f m (job t) := by
  induction t with
  | active | returned => trivial
  | joining _ _ _ l r il ir =>
    refine ⟨il (fun {xs ys _ _} a b diff => ?_),ir (fun {xs ys _ _} a b diff => ?_),?_⟩
    · exact ok (xs := false::xs) (ys := false::ys) a b (by simp [diff])
    · exact ok (xs := true::xs) (ys := true::ys) a b (by simp [diff])
    · intro a ha b hb
      obtain ⟨xs,_,on,rfl⟩ := locate ha
      obtain ⟨ys,_,other,rfl⟩ := locate hb
      exact ok (xs := false::xs) (ys := true::ys) on other (by simp)

end ViveProofs.Concurrency.Interference
