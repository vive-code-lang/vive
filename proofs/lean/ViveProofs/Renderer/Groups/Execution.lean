-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Groups.Step

/-! Fuel counts one reached label, including call, return and jump.
    The agreement covers arbitrary finite call depths and recursion. -/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native Reference.Machine
open Vive.C.Scalar
open ScalarC.Group
variable {p : Checked} {u : Vive.C.TranslationUnit} {notes : Typing.Notes} {root symbol : String}
variable {img : Image p root symbol u notes} {policy : RunPolicy} {m : Memory} {store : Store}

def Agreement (img : Image p root symbol u notes) (mem : Memory) (source : Result (Stop × Memory)) :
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

private theorem agree (typed : Typing.WellTyped p root notes) (current : Related img policy m src target) (fuel : Nat) :
    Agreement img m (execFrom p policy fuel src) (Program.run u.definitions fuel target) := by
  induction fuel generalizing src target with
  | zero =>
    cases current with
    | next _ _ => rfl
    | done live supplied => exact ⟨_,rfl,live,supplied⟩
  | succ n ih =>
    cases current with
    | done live supplied => exact ⟨_,rfl,live,supplied⟩
    | next active stack =>
      obtain ⟨_,ran,rel⟩ := matched (m := m) typed active stack
      rw [continues ran,Program.run]
      exact ih rel

/-- The parsed unit has no undefined behavior at any fuel. Whenever
    it returns, the Reference execution returns the same status, with
    each live output initialized and matched to its scalar C object. -/
theorem validated_result (img : Image p root symbol u notes) (typed : Typing.WellTyped p root notes)
    (has : Workers.Initialized img.root.proc (entrySlots img.root.proc args))
    (cells : Stored img.root store (entrySlots img.root.proc args)) (fuel : Nat) :
    Agreement img m (exec p policy fuel (frame img.root.proc args) [] m)
      (Program.invoke u.definitions symbol fuel store) :=
  agree typed (initial_frame img typed has cells) fuel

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
