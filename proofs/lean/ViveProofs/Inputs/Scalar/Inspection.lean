-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Reach
import Vive.Core.ScalarInputs

/-! Scalar read permission can be established by checking bodies,
    or by using read-only declarations at linked boundaries.
    Ordinary steps must preserve the slot. Each non-window actual
    receiving it carries a corresponding callee obligation. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core
open ScalarInputs (Formal)

def Body (q : CheckedProc) (i : Nat) (active : Available) :=
  ScalarInputs.eligible q i ∧ ∀ ins ∈ q.code.toList, Kind.word.permits q.decl active i ins

def provider? (decl : Proc) := match decl.nativeLeaf with
  | some (.linked w) => some w
  | _ => none

def Check (grants : Bool) (q : CheckedProc) (i : Nat) (active : Available) :=
  match provider? q.decl with
  | none => Body q i active
  | some w => if grants then i ∈ w.readOnly else Body q i active

def Observed (g : Checked) (grants : Bool) (active : Available) (j : Formal) :=
  ∃ q, g.findProc? j.1 = some q ∧ Check grants q j.2 active

def Authorized (g : Checked) (grants : Bool) (r : Formal) :=
  ∀ j, Traversal g r j → Observed g grants (fun _ => True) j

def inspect (g : Checked) (grants : Bool) (xs : List Formal) (j : Formal) :=
  if grants then match (g.findProc? j.1).bind (·.decl.nativeLeaf) with
    | some (.linked w) => w.readOnly.contains j.2
    | _ => ScalarInputs.validates g xs j
  else ScalarInputs.validates g xs j

def checked (g : Checked) (grants : Bool) (r : Formal) :=
  let xs := ScalarInputs.forwardingPlan g r
  xs.contains r && xs.all (inspect g grants xs)

private theorem row (xs : List Formal) (j : Formal) (read : g.findProc? j.1 = some q) :
    ScalarInputs.validates g xs j ↔ Body q j.2 (· ∈ xs) := by
  simp only [ScalarInputs.validates,ScalarInputs.validatesWith,read,Option.any_some,Body,Bool.and_eq_true,←Array.all_toList,List.all_eq_true,permits_iff]

theorem inspect_iff (g : Checked) (grants : Bool) (xs : List Formal) (j : Formal) :
    inspect g grants xs j ↔ Observed g grants (· ∈ xs) j := by
  unfold inspect Observed
  cases e : g.findProc? j.1
  · cases grants <;> simp only [ScalarInputs.validates,ScalarInputs.validatesWith,e,Option.any_none,Option.bind_none] <;> simp
  rename_i q
  have test := row xs j e
  simp only [Option.some.injEq,exists_eq_left',Option.bind_some]
  cases grants <;> cases h : q.decl.nativeLeaf
  all_goals first
    | solve | simp [Check,provider?,h,test]
    | rename_i w; cases w <;> simp [Check,provider?,h,test]

theorem checked_iff : checked g mode r ↔ r ∈ ScalarInputs.forwardingPlan g r ∧
    ∀ j ∈ ScalarInputs.forwardingPlan g r, Observed g mode (· ∈ ScalarInputs.forwardingPlan g r) j := by
  simp [checked,List.all_eq_true,inspect_iff]

theorem Body.assigned (b : Body q i a) (m : Sends q i k) : a k := by
  obtain ⟨_,_,_,_,_,read,slot⟩ := m
  exact (b.2 _ read _ slot).1

theorem Body.replace (b : Body q i a) (h : ∀ j, Sends q i j → t j) : Body q i t := by
  refine ⟨b.1,fun ins m => ?_⟩
  have yes := b.2 ins m
  unfold Kind.permits
  split
  · exact fun j slot => ⟨h _ ⟨_,_,_,_,_,m,slot⟩,(yes j slot).2⟩
  · rw [Kind.permits.eq_3] at yes <;> assumption
  · trivial

theorem Check.replace (b : Check grants q i a) (h : ∀ j, Sends q i j → t j) : Check grants q i t := by
  cases grants <;> cases e : provider? q.decl <;> simp only [Check,e,if_true,Bool.false_eq_true,if_false] at b ⊢
  all_goals first | exact b | exact b.replace h

theorem Observed.replace (m : Observed g mode a j) (s : ∀ k ∈ children g j, t k) : Observed g mode t j := by
  obtain ⟨q,found,go⟩ := m
  exact ⟨q,found,go.replace (fun _ x => s _ ((forwards _).mpr (.inr ⟨_,found,x⟩)))⟩

/-- With valid reached positions, the recursive check succeeds iff
    each reached formal passes the local test, including overrides. -/
theorem checked_of_valid (ok : WellFormed g r) : checked g mode r ↔ Authorized g mode r := by
  rw [checked_iff]
  constructor
  · intro h j m
    exact (h.2 _ ((plan ok).mpr m)).replace (fun _ _ => trivial)
  · intro h
    refine ⟨(plan ok).mpr (.root (by simp)),fun j m => ?_⟩
    have step := (plan ok).mp m
    exact (h _ step).replace (fun _ c => (plan ok).mpr (step.next c))

end ViveProofs.Inputs.Scalar
