-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Host
import ViveProofs.Scheduling.Fault.Tree
import Vive.Compiler.Correspondence.Tasks.History.Visit

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference

open Scheduler (Activation Task)
open Interleaving
open Vive.Compiler.Correspondence.Scheduling (Branch turn phase forms)
open Vive.Compiler.Correspondence.Tasks.History (child)

abbrev Located (p : Checked) := Fault.Located p (fun _ => True)

theorem Located.next {d : Hosted.Driver σ} (h : Located p s)
    (run : Hosted.step d p cfg policy tick w s g = .ok (t,v)) : Located p t :=
  (h.visit (Fault.driven_preserves (f := fun _ => g) (tick := tick)) run).map (fun _ _ => True.intro)

namespace Projection
variable (b : Projection copies original) {d : Hosted.Driver σ}

/-- Exactly one selection can consult an admission policy.
    The projected tree follows the same worker path. -/
theorem step (here : Located copies s) (run : Hosted.step (b.provider d) copies cfg policy tick w s g = .ok (t,v)) :
    ∃ pick : Option Activation, ∀ f, (∀ a, pick = some a → f (b.leaf a) = g a) →
      Hosted.step d original cfg policy tick w (b.task s) f = .ok (b.task t,v) := by
  induction here generalizing tick t with
  | @active a ok =>
    have found := ok.1
    rw [Fault.Member,Checked.findProc?_eq] at found
    have member := List.mem_of_find?_eq_some found
    exact ⟨some a,fun _ eq => b.select member (eq a rfl) run⟩
  | done | fault => cases run; exact ⟨none,fun _ _ => rfl⟩
  | @joining l r a site cut _ _ _ il ir =>
    cases take : turn tick l r with
    | child side =>
      cases side with
      | left =>
        let branch_ : Branch := ⟨a,site,cut,.left,r⟩
        obtain ⟨u,first,rfl⟩ := child (b := branch_) take run
        obtain ⟨chosen,move⟩ := il first
        exact ⟨chosen,fun f same => b.nest (c := branch_) take (move f same)⟩
      | right =>
        let branch_ : Branch := ⟨a,site,cut,.right,l⟩
        obtain ⟨u,first,rfl⟩ := child (b := branch_) take run
        obtain ⟨chosen,move⟩ := ir first
        exact ⟨chosen,fun f same => b.nest (c := branch_) take (move f same)⟩
    | propagate | collect =>
      refine ⟨none,fun f _ => ?_⟩
      obtain ⟨rfl,done⟩ := b.direct (next₂ := Hosted.select d original cfg policy f) (z := w) (by simp [take]) run
      exact done

end Projection

end ViveProofs.Scheduling.Copies
