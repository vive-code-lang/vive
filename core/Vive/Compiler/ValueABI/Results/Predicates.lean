-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Bounds

/-! Use the admitted input constraints and the comparisons on the path
to a return to establish the recursive constraints of its result. -/
namespace Vive.Compiler.ValueABI.Results

private def lookup (t : Test) : Facts → Option Bool
  | [] => none
  | h :: fs => if h.test = t then some h.taken else lookup t fs

private theorem lookup_sound (holds : Holds w fs) (hit : lookup t fs = some b) : t.run w = b := by
  induction fs with
  | nil => cases hit
  | cons h fs ih =>
    obtain ⟨ok,tail⟩ := holds_cons.mp holds
    unfold lookup at hit
    split at hit
    · cases hit
      rwa [← ‹h.test = t›]
    · exact ih tail hit

private def known (t : Test) (fs : Facts) : Option Bool :=
  if t.a = t.b then some (t.op.eval 0 0)
  else match lookup t fs with
    | some b => some b
    | none => (Interval.bound fs t.a).decideTest (Interval.bound fs t.b) t.op

private theorem known_sound (holds : Holds w fs) (hit : known t fs = some b) : t.run w = b := by
  unfold known at hit
  split at hit
  · cases hit
    unfold Test.run
    rw [‹t.a = t.b›]
    cases t.op <;> simp [Core.IR.Cmp.eval]
  · split at hit
    · exact lookup_sound holds (by simp [*])
    · exact Interval.decision (Interval.bound_cover holds) (Interval.bound_cover holds) hit

/-- A known discriminant makes its active constructor's requirements available. -/
private def active (fs : Facts) : Plan → Facts
  | .skip => []
  | .require t => [⟨t,true⟩]
  | .both a b => active fs a ++ active fs b
  | .select t a b =>
    match known t fs with
    | none => []
    | some true => active fs a
    | some false => active fs b

variable {entry : Plan}

private theorem active_sound (env : Holds w fs) (valid : entry.run w) : Holds w (active fs entry) := by
  induction entry with
  | skip => exact holds_nil
  | require _ => simpa [active,Plan.run] using valid
  | both _ _ l r =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp valid
    exact holds_append.mpr ⟨l left,r right⟩
  | select t a b l r =>
    unfold active
    cases which : known t fs with
    | none => exact holds_nil
    | some result =>
      have truth := known_sound env which
      simp only [Plan.run,truth] at valid
      cases result
      · exact r valid
      · exact l valid

def infer (entry : Plan) (facts : Facts) (a : Atom) := Interval.bound (facts ++ active facts entry) a

theorem infer_cover (valid : entry.run w) (facts : Holds w fs) : (infer entry fs a).Covers (a.get w) :=
  Interval.bound_cover (holds_append.mpr ⟨facts,active_sound facts valid⟩)

def predict (entry : Plan) (facts : Facts) (t : Test) : Option Bool :=
  known t (facts ++ active facts entry)

theorem predict_sound (valid : entry.run w) (facts : Holds w fs) (found : predict entry fs t = some b) :
    t.run w = b :=
  known_sound (holds_append.mpr ⟨facts, active_sound facts valid⟩) found

def entails (entry : Plan) (fs : Facts) : Plan → Bool
  | .skip => true
  | .require t => predict entry fs t == some true
  | .both a b => entails entry fs a && entails entry fs b
  | .select t a b =>
    let result := predict entry fs t
    (result == some false || entails entry (⟨t,true⟩ :: fs) a) &&
      (result == some true || entails entry (⟨t,false⟩ :: fs) b)

theorem entails_sound (pass : entails entry fs p) (valid : entry.run w) (facts : Holds w fs) : p.run w := by
  induction p generalizing fs with
  | skip => rfl
  | require t => exact predict_sound valid facts (eq_of_beq pass)
  | both a b l r =>
    simp only [entails, Bool.and_eq_true] at pass
    simp [Plan.run,l pass.1 facts,r pass.2 facts]
  | select t a b l r =>
    simp only [entails,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at pass
    rw [Plan.run]
    cases test : t.run w
    · rcases pass.2 with wrong | right
      · cases test.symm.trans (predict_sound valid facts wrong)
      · exact r right (holds_cons.mpr ⟨test,facts⟩)
    · rcases pass.1 with wrong | left
      · cases test.symm.trans (predict_sound valid facts wrong)
      · exact l left (holds_cons.mpr ⟨test,facts⟩)

end Vive.Compiler.ValueABI.Results
