-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Predicates
import Vive.Compiler.ValueABI.Codec
import Vive.Compiler.ValueABI.Flow

/-! Translate logical result checks into conditions on the words
present at this program point. A successful proof exhibits a complete
encoding, including all its otherwise unconstrained raw fields. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference

/-- Recover every returned word from its public parameter position. -/
def payload (slots : Slots) (base : Nat) : Words := fun i =>
  match slots[base+i]?.join with
  | some (.word value) => value
  | _ => 0

theorem payload_cell (hit : slots[base+i]? = some (some (.word v))) :
    payload slots base i = v := by simp [payload,hit]

def Encoded (s : Shape) (slots : Slots) (base : Nat) :=
  ∃ value ws, Encoding s value ws ∧ ∀ (i : Nat) v, ws[i]? = some v → slots[base+i]? = some (some (.word v))

private def variableAt (homes : Homes) (base : Nat) : Atom → Option Atom
  | .word i => homes[base+i]?.join
  | .biased i => (homes[base+i]?.join).map flip
  | .constant c => some (.constant c)

private theorem variable_sound (env : Knows w homes slots) (hit : variableAt homes base a = some a') :
    a'.get w = a.get (payload slots base) := by
  cases a with
  | constant c => cases hit; rfl
  | word i => exact (payload_cell (env.cell _ _ hit)).symm
  | biased i =>
    obtain ⟨x,found,rfl⟩ := Option.map_eq_some'.mp hit
    rw [flip_get,Atom.get,payload_cell (env.cell _ _ found)]

private def question (homes : Homes) (base : Nat) (t : Test) : Option Test := do
  return ⟨t.op,← variableAt homes base t.a,← variableAt homes base t.b⟩

private theorem question_sound (env : Knows w homes slots) (hit : question homes base t = some u) :
    u.run w = t.run (payload slots base) := by
  obtain ⟨_,a,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,b,last⟩ := Option.bind_eq_some.mp hit
  cases last
  simp only [Test.run,variable_sound env a,variable_sound env b]

def subst (homes : Homes) (base : Nat) : Plan → Option Plan
  | .skip => some .skip
  | .require t => do return .require (← question homes base t)
  | .both a b => do return .both (← subst homes base a) (← subst homes base b)
  | .select t a b => do return .select (← question homes base t) (← subst homes base a) (← subst homes base b)

theorem subst_sound (env : Knows w homes slots) (hit : subst homes base p = some q) :
    q.run w = p.run (payload slots base) := by
  induction p generalizing q with
  | skip => cases hit; rfl
  | require t =>
    obtain ⟨_,found,last⟩ := Option.bind_eq_some.mp hit
    cases last
    exact question_sound env found
  | both a b l r =>
    obtain ⟨_,x,hit⟩ := Option.bind_eq_some.mp hit
    obtain ⟨_,y,last⟩ := Option.bind_eq_some.mp hit
    cases last
    simp only [Plan.run,l x,r y]
  | select t a b l r =>
    obtain ⟨_,case_,hit⟩ := Option.bind_eq_some.mp hit
    obtain ⟨_,x,hit⟩ := Option.bind_eq_some.mp hit
    obtain ⟨_,y,last⟩ := Option.bind_eq_some.mp hit
    cases last
    simp only [Plan.run,question_sound env case_,l x,r y]

def filled (homes : Homes) (base k : Nat) := (List.range k).all fun i => homes[base+i]?.join.isSome

private theorem occupied (env : Knows w homes slots) (good : filled homes base n) (inside : i < n) :
    slots[base+i]? = some (some (.word (payload slots base i))) := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp good i (List.mem_range.mpr inside))
  have cell := env.cell _ _ hit
  rw [payload_cell cell,cell]

def proves (entry : Plan) (out : Shape) (base : Nat) (homes : Homes) (facts : Facts) :=
  filled homes base out.width && (subst homes base (out.plan 0)).any (entails entry facts)

theorem proves_sound (out : Shape) (type_ : out.valid) (checked : proves entry out base homes facts)
    (env : Knows w homes slots) (valid : entry.run w) (known : Holds w facts) : Encoded out slots base := by
  obtain ⟨all,checks⟩ := Bool.and_eq_true_iff.mp checked
  cases translated : subst homes base (out.plan 0) <;> simp [translated] at checks
  have pass := entails_sound checks valid known
  rw [subst_sound env translated, out.plan_iff type_] at pass
  refine ⟨_,_,out.encoded pass,?_⟩
  intro i v hit
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  rw [window_size] at inside
  simp [window,inside] at hit
  rw [← hit]
  exact occupied env all inside

end Vive.Compiler.ValueABI.Results
