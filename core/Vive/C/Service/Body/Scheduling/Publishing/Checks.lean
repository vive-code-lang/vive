-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.Commands
import Vive.C.Service.Body.Scheduling.Shield
import Vive.C.Service.Body.Scheduling.Frontier

/-!
# Checking each publication transition

The single condition signal can serve the blocked acquire when
there is at most one waiter. A pending unlocked read is introduced
by a successful acquire on the same lane. Only a different subtree
may run while that particular reader is parked.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

def diverges : Path → Path → Bool
  | a::as,b::bs => a != b || diverges as bs
  | _,_ => false

theorem siblings (h : diverges p q) :
    ∃ common a b xs ys, a ≠ b ∧ p = common ++ a::xs ∧ q = common ++ b::ys := by
  induction p generalizing q with
  | nil => cases q <;> contradiction
  | cons a ps ih =>
    cases q with
    | nil => contradiction
    | cons b qs =>
      by_cases pair : a = b
      · subst b
        obtain ⟨pre,x,y,l,r,ne,hx,hy⟩ := ih (by simpa [diverges] using h)
        exact ⟨a::pre,x,y,l,r,ne,congrArg (a::·) hx,congrArg (a::·) hy⟩
      · exact ⟨[],a,b,ps,qs,pair,rfl,rfl⟩

def detailed : Task → Bool
  | .active _ g | .blocked _ _ g => g == .effect
  | .joined s l r => s.granularity == .effect && detailed l && detailed r
  | _ => true

def Legal (s : State) := (detailed s.1 ∧ waiting s.1 ≤ 1) ∧ (s.2.first = none → readers s = [])
instance : Decidable (Legal s) := by unfold Legal; infer_instance

def Pending (s : State) (e : Mark) (t : State) (p : Path) :=
  (p ∈ readers s ∧ diverges p e.lane ∧ s.1.locate p = t.1.locate p) ∨
  (e.lane = p ∧ e.acquired.isSome)
instance : Decidable (Pending s e t p) := by unfold Pending; infer_instance

def Follows (s : State) (e : Mark) (t : State) :=
  snapshot t.2 = e.next ∧ (e.cmd = .read → e.before.observed = none) ∧
    ∀ p ∈ readers t, Pending s e t p
instance : Decidable (Follows s e t) := by unfold Follows; infer_instance

private def permits (s : State) (e : Mark) : Option Turn → Bool
  | some turn => decide (Follows s e (turn.apply s))
  | none => true

def inspect (defs : Definitions) (s : State) (started := true) : Bool :=
  decide (Legal s) && s.1.selectors.all fun i => every (permits s (mark s i)) (visit defs i started s.2 s.1)

def Checked (defs : Definitions) (s : State) (started := true) := Legal s ∧
  ∀ cfg i t, (step defs i started s).run cfg = some t → Follows s (mark s i) t

theorem checked (ok : inspect defs s started) : Checked defs s started := by
  obtain ⟨legal,steps⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true legal,fun cfg i t ran => ?_⟩
  obtain ⟨j,mem,eq,recorded⟩ := marked (defs := defs) (started := started) s i
  have hit := List.all_eq_true.mp steps j mem
  simp only [recorded,eq] at hit
  have holds := run_ok (cfg := cfg) hit
  rw [step,Effect.run_map] at ran
  obtain ⟨turn,took,rfl⟩ := Option.map_eq_some'.mp ran
  rw [took] at holds
  exact of_decide_eq_true holds

end Vive.C.Service.Body.Scheduling.Publishing
