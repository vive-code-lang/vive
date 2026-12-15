-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Adapter.Landing

/-! Link a finite family of instruction segments by an invariant. Each
    abstract state names its exact live frame, eventual result and a
    natural potential that pays for both local and nested work. -/
namespace Vive.Core.Reference.Library.Adapter.Flow
open Machine

structure Site (S M : Type) where
  pc : Nat
  frame : S
  memory : M

structure End (S M : Type) where
  ok : Bool
  out : S
  final : M

inductive Target (S M : Type) where
  | more (s : Site S M)
  | done (r : End S M)

variable {I W V : Type}

def Site.eval (s : Site (Template W V) Nat) (e : Env W V) : Site Slots Memory :=
  ⟨s.pc,e.slots s.frame,e.memory s.memory⟩
def End.eval (r : End (Template W V) Nat) (e : Env W V) : End Slots Memory :=
  ⟨r.ok,e.slots r.out,e.memory r.final⟩
def Target.eval (t : Target (Template W V) Nat) (e : Env W V) : Target Slots Memory :=
  match t with | .more s => .more (s.eval e) | .done r => .done (r.eval e)

def Site.locate (s : Site Slots Memory) (proc : CheckedProc) : Machine.Frame := ⟨proc,s.pc,s.frame⟩

structure Invariant (I : Type) where
  policy : I → RunPolicy
  state : I → Site Slots Memory
  result : I → End Slots Memory
  potential : I → Nat

/-- Facts about a loop state regardless of the next phase selected. -/
structure Invariant.At (g : Invariant I) (x : I) (cfg : RunPolicy) (out : End Slots Memory)
    (here : Site Slots Memory) (work : Nat) : Prop where
  policy : g.policy x = cfg
  result : g.result x = out
  state : g.state x = here
  cost : g.potential x = work

def Invariant.run (g : Invariant I) (p : Checked) (q : CheckedProc) (n : Nat) (x : I) :=
  let s := g.state x
  let r := g.result x
  Returns p (g.policy x) n (s.locate q) s.memory r.ok r.out r.final

def Target.reach (t : Target Slots Memory) (p : Checked) (q : CheckedProc)
    (policy : RunPolicy) (fuel : Nat) (src : Site Slots Memory) :=
  match t with
  | .more dst => Leads p policy fuel (src.locate q) src.memory (dst.locate q) dst.memory
  | .done r => Returns p policy fuel (src.locate q) src.memory r.ok r.out r.final

theorem Target.extend {t : Target Slots Memory} (h : t.reach p q policy n src) (le : n ≤ fuel) :
    t.reach p q policy fuel src := by
  cases t with
  | more _ => exact fun cont => (h cont).extend (Nat.add_le_add_right le _)
  | done _ => exact Returns.extend h le

def Invariant.continues (g : Invariant I) (x y : I) (u : Nat) (dst : Site Slots Memory) :=
  g.policy y = g.policy x ∧ g.result y = g.result x ∧ g.state y = dst ∧ (u+1)+g.potential y ≤ g.potential x

def Invariant.progress (g : Invariant I) (x : I) (units : Nat) : Target Slots Memory → Prop
  | .more dst => ∃ y, g.continues x y units dst
  | .done r => g.result x = r ∧ units+1 ≤ g.potential x

structure Proof (g : Invariant I) (p : Checked) (q : CheckedProc) where
  rate : Nat
  runs : ∀ x, g.run p q (rate*g.potential x) x

def Invariant.localStep (g : Invariant I) (p : Checked) (q : CheckedProc) (rate : Nat) :=
  ∀ x, ∃ u t, g.progress x u t ∧ t.reach p q (g.policy x) (rate*(u+1)) (g.state x)

private theorem iterate {g : Invariant I} (step : g.localStep p q rate) (h : g.potential x = n) :
    g.run p q (rate*g.potential x) x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨u,t,sound,advance⟩ := step x
    cases t with
    | more dst =>
      obtain ⟨y,pol,res,state,le⟩ := sound
      have cont := ih (g.potential y) (by omega) rfl
      unfold Invariant.run at cont
      rw [pol,res,state] at cont
      have enough : rate*(u+1)+rate*g.potential y ≤ rate*g.potential x := by
        rw [←Nat.mul_add]; exact Nat.mul_le_mul_left rate le
      exact (advance cont).extend enough
    | done r =>
      obtain ⟨out,le⟩ := sound
      unfold Invariant.run
      rw [out]
      exact Returns.extend advance (Nat.mul_le_mul_left rate le)

def Proof.ofSteps {rate : Nat} {g : Invariant I} (step : g.localStep p q rate) : Proof g p q :=
  ⟨rate,fun _ => iterate step rfl⟩

/-- Each modeled call begins at an invariant state with the same return and
    one unit of potential per work item plus a fixed allowance. -/
def Proof.implementation {g : Invariant I} {spec : X → Call}
    (c : Proof g p q) (vacant : VacantLocals q n) (base : Nat)
    (enters : ∀ x, let a := spec x
      ∃ i, g.At i a.policy ⟨a.ok,a.out,a.final⟩
        ⟨0,a.args ++ Array.replicate n none,a.initial⟩ (a.units + base)) :
    Implementation spec p q where
  cost := ⟨c.rate * base,c.rate⟩
  executes x := by
    obtain ⟨i,cfg,out,start,fuel⟩ := enters x
    have h := c.runs i
    rw [Invariant.run,cfg,out,start,fuel,Nat.mul_add,Nat.add_comm] at h
    unfold Call.runs
    rw [Machine.frame,entry_vacant_locals vacant]
    exact h

end Vive.Core.Reference.Library.Adapter.Flow
