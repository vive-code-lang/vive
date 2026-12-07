-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Groups.Step

/-! Fuel counts one reached label, including call, return and jump.
    The agreement covers arbitrary finite call depths and recursion. -/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native Reference.Machine
open Vive.C.Scalar
open ScalarC.Group
variable {p : Checked} {u : Vive.C.TranslationUnit} {notes : Typing.Notes} {root symbol : String}
variable {extra : Extra p u.definitions}
variable {img : Image p root symbol u notes extra} {policy : RunPolicy} {m : Memory} {store : Store}

def Agreement (img : Image p root symbol u notes extra) (mem : Memory) (source : Result (Stop × Memory)) :
    Program.State → Prop
  | .undefined => False
  | .running .. => source = .error "value execution exhausted its instruction fuel"
  | .returned ok dest => ∃ slots, source = .ok (.returned ok slots,mem) ∧
      Stored img.root dest slots ∧ Workers.SuppliedExit img.root.proc ok slots

private def execFrom (p : Checked) (policy : RunPolicy) (fuel : Nat) : Next → Result (Stop × Memory)
  | .next f stack mem => exec p policy fuel f stack mem
  | .stop out mem => .ok (out,mem)

private theorem continues (step_ : advance p policy f stack mem = .ok next) :
    execFrom p policy (n+1) (.next f stack mem) = execFrom p policy n next := by
  rw [execFrom,exec,step_]
  cases next <;> rfl

/-- Consecutive transitions of the Reference machine. The index counts
    actual instructions, including calls and returns. -/
inductive Steps (p : Checked) (policy : RunPolicy) : Next → Nat → Next → Prop where
  | refl : Steps p policy start 0 start
  | step (first : advance p policy f ks mem = .ok next) (rest : Steps p policy next n last_) :
      Steps p policy (.next f ks mem) (n+1) last_

private theorem executes (steps : Steps p policy start n last_) :
    execFrom p policy (fuel+n) start = execFrom p policy fuel last_ := by
  induction steps with
  | refl => rfl
  | step ran _ ih => rw [←Nat.add_assoc,continues ran,ih]

/-- Each C block executes between one and `width` Reference instructions. -/
abbrev Simulates (img : Image p root symbol u notes extra) (policy : RunPolicy) (m : Memory) (width : Nat) :=
  ∀ {f initial pc slots store parents saved_}, Active img policy f initial pc slots store →
    Stack img policy f initial parents saved_ →
      ∃ n next, 0 < n ∧ n ≤ width ∧ Steps p policy (.next ⟨f.proc,pc,slots⟩ parents m) n next ∧
        Related img policy m next (Program.step u.definitions f.worker ⟨Vive.C.label pc,store⟩ saved_)

private theorem agree (pos : 0 < width) (matches_ : Simulates img policy m width)
    (current : Related img policy m src target) (fuel : Nat) :
    ∃ n, fuel ≤ n ∧ n ≤ fuel*width ∧
      Agreement img m (execFrom p policy n src) (Program.run u.definitions fuel target) := by
  induction fuel generalizing src target with
  | zero =>
    refine ⟨0,by omega,by omega,?_⟩
    cases current with
    | next _ _ _ _ => rfl
    | one _ _ => rfl
    | done live supplied => exact ⟨_,rfl,live,supplied⟩
  | succ fuel ih =>
    cases current with
    | done live supplied =>
      exact ⟨fuel+1,by omega,Nat.le_mul_of_pos_right _ pos,_,rfl,live,supplied⟩
    | one first rest =>
      obtain ⟨n,lower,upper,ran⟩ := ih rest
      refine ⟨n+1,by omega,by rw [Nat.succ_mul]; omega,?_⟩
      rw [continues first,Program.run]
      exact ran
    | next active stack loc same =>
      obtain ⟨k,_,progress,limit,steps,rel⟩ := matches_ active stack
      obtain ⟨n,lower,upper,ran⟩ := ih rel
      refine ⟨n+k,by omega,by rw [Nat.succ_mul]; omega,?_⟩
      rw [executes steps,Program.run]
      simpa only [Program.step,same] using ran

theorem result_within (img : Image p root symbol u notes extra) (typed : Typing.WellTyped p root notes)
    (pos : 0 < width) (matches_ : Simulates img policy m width)
    (has : Workers.Initialized img.root.proc (entrySlots img.root.proc args))
    (cells : Stored img.root store (entrySlots img.root.proc args)) (fuel : Nat) :
    ∃ n, fuel ≤ n ∧ n ≤ fuel*width ∧
      Agreement img m (exec p policy n (frame img.root.proc args) [] m) (Program.invoke u.definitions symbol fuel store) :=
  agree pos matches_ (initial_frame img typed has cells) fuel

theorem single (img : Image p root symbol u notes) (typed : Typing.WellTyped p root notes) :
    Simulates img policy m 1 := by
  intro _ _ _ _ _ _ _ active stack
  obtain ⟨_,ran,rel⟩ := matched typed active stack
  exact ⟨1,_,by decide,by decide,.step ran .refl,rel⟩

/-- The parsed unit has no undefined behavior at any fuel. Whenever
    it returns, the Reference execution returns the same status, with
    each live output initialized and matched to its scalar C object. -/
theorem validated_result (img : Image p root symbol u notes) (typed : Typing.WellTyped p root notes)
    (has : Workers.Initialized img.root.proc (entrySlots img.root.proc args))
    (cells : Stored img.root store (entrySlots img.root.proc args)) (fuel : Nat) :
    Agreement img m (exec p policy fuel (frame img.root.proc args) [] m)
      (Program.invoke u.definitions symbol fuel store) := by
  obtain ⟨n,lower,upper,ran⟩ := result_within (m := m) (policy := policy) img typed (by decide) (single img typed) has cells fuel
  have eq : n = fuel := by omega
  exact eq ▸ ran

theorem Agreement.returns (pair_ : Agreement img m (.ok (out,final)) target) :
    ∃ ok slots dest, out = .returned ok slots ∧ final = m ∧ target = .returned ok dest ∧
      Stored img.root dest slots ∧ Workers.SuppliedExit img.root.proc ok slots := by
  cases target with
  | undefined => contradiction
  | running => contradiction
  | returned ok dest =>
    obtain ⟨slots,done,held⟩ := pair_
    cases done
    exact ⟨ok,slots,dest,rfl,rfl,rfl,held⟩

end ViveProofs.Renderer.Groups
