-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Call
import Vive.Core.Reference.BankLifetime.Leave
import Vive.Core.Reference.BankLifetime.Launch

namespace Vive.Core.Reference.BankLifetime
namespace Linked
open Scheduler (Task Activation)
open Table (Flow)
variable {a : Activation} {rule : Classifier}

theorem Active.inspect (all : Covered p rule) (ok : Active p need a rule) (ran : Scheduler.active p cfg policy a w = .ok (t,z))
    (primitive : ∀ {op y n}, a.frame.proc.code[a.frame.pc]? = some (.step op y n) → rule a.frame.proc op → Advances a w y n t z) :
    Admitted p need t rule ∧ Transition (.active a) w t z := by
  cases site : a.frame.proc.code[a.frame.pc]? with
  | none =>
    have peek : a.frame.proc.code[a.frame.pc]! = .step .joinStart 0 0 := by
      rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,site]; rfl
    have absent : Parallel.site a.frame.proc a.frame.pc = .error "expected parallel dispatch" := by
      simp [Parallel.site,site]; rfl
    simp [Scheduler.active,peek,absent,bind,Except.bind,pure,Except.pure] at ran
    split at ran <;> cases ran
    exact ⟨.live ⟨ok.code,ok.size,fun h => h,ok.stack⟩,.same _ _⟩
  | some ins =>
    cases ins with
    | ret => exact ok.ret site ran
    | jump => exact ok.jump site ran
    | fault => exact ok.stop site ran
    | step op y n =>
      obtain ⟨edges,kind⟩ := ok.code.edges site
      unfold accepts at kind
      split at kind
      · exact ok.launch all site ran
      · exact ok.call all site ran
      · exact ok.raw edges (primitive site kind)

theorem Active.advance (all : Covered p) (ok : Active p need a) (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Admitted p need t ∧ Transition (.active a) w t z := by
  apply ok.inspect all ran
  intro op y n site kind
  have real : direct a.frame.proc.decl a.banks.size op := by rwa [ok.size]
  exact step_direct real site ran

def Each (P : Activation → Prop) : Task → Prop
  | .active a => P a
  | .returned .. => True
  | .joining _ _ _ l r => Each P l ∧ Each P r

theorem each_true : Each (fun _ => True) t := by induction t <;> simp_all [Each]

def Inspected (p : Checked) (rule : Classifier) (P : Activation → Prop)
    (limit : σ → Nat) (go : Activation → σ → Result (Task × σ)) :=
  ∀ {need a z t w}, Active p need a rule → go a z = .ok (t,w) → Each P t →
    Admitted p need t rule ∧ Flow (positions (.active a)) (limit z) (positions t) (limit w)

theorem Admitted.visitWhen (before : Admitted p need t rule) (handles : Inspected p rule P limit go)
    (ran : Scheduler.visit go tick w t = .ok (u,z)) (check : Each P u) :
    Admitted p need u rule ∧ Flow (positions t) (limit w) (positions u) (limit z) := by
  induction before generalizing tick u z with
  | live current => exact handles current ran check
  | returned ok => cases ran; exact ⟨.returned ok,.same _ _⟩
  | fault => cases ran; exact ⟨.fault,.same _ _⟩
  | @fork _ v _ _ _ site parent resume l r il ir =>
    rw [Scheduler.visit.eq_def] at ran
    dsimp only at ran
    split at ran
    · cases ran; exact ⟨.fault,.vacate _ _⟩
    · cases ran; exact ⟨.fault,.vacate _ _⟩
    · rename_i _ xs _ _ _ ys _ _
      obtain ⟨_,_,done⟩ := Result.bind_ok ran
      cases done
      cases l with
      | returned left =>
        cases r with
        | returned right =>
          refine ⟨.live (parent.here rfl (resume _ _) (by simp [Scheduler.restore_size]) rfl rfl),?_⟩
          have flow := merged (s := v.frame.slots) (banks := v.banks) (tail := savedBanks v.stack v.saved)
            (xs := xs) (ys := ys) (n := limit w) site.separate left right
          simp only [←CallSlots.restore_eq] at flow
          exact flow
    · split at ran
      all_goals try split at ran
      all_goals
        obtain ⟨⟨t,z⟩,did,done⟩ := Result.bind_ok ran
        cases done
        first
        | obtain ⟨next,flow⟩ := il did check.1
          exact ⟨.fork parent resume next r,flow.left _⟩
        | obtain ⟨next,flow⟩ := ir did check.2
          exact ⟨.fork parent resume l next,(flow.left _).right _⟩

/-- Interface shared by the ordinary and host-aware scheduler traversals. -/
def Handles (p : Checked) (limit : σ → Nat) (go : Activation → σ → Result (Task × σ)) :=
  ∀ {need a z t w}, Active p need a → go a z = .ok (t,w) →
    Admitted p need t ∧ Flow (positions (.active a)) (limit z) (positions t) (limit w)

theorem Admitted.visit (before : Admitted p need t) (handles : Handles p limit go)
    (ran : Scheduler.visit go tick w t = .ok (u,z)) :
    Admitted p need u ∧ Flow (positions t) (limit w) (positions u) (limit z) :=
  before.visitWhen (P := fun _ => True) (fun ready move _ => handles ready move) ran each_true

end Linked

end Vive.Core.Reference.BankLifetime
