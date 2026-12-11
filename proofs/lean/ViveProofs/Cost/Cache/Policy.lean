-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Walk

/-! The source worklist observes refusal and sparse-preservation facts
    through a vector of enabled refusal edges. This vector is local to
    a body even when the dependency environment is much larger. -/
namespace ViveProofs.Cost.Cache.Policy

open Vive.Core Check.Flow

def atSite (f : Nat → Op → Bool) (pc : Nat) : Instr → Bool
  | .step op .. => f pc op
  | _ => false

def decision (d : Proc) (code : Array Instr) (quiet : Std.HashSet String) (plan : CallFrame.Plan) :=
  let may := d.mayRefuse quiet.contains
  VacantSuffix.possible (VacantSuffix.analyze code plan may)

def choices (d : Proc) (code : Array Instr) (quiet : Std.HashSet String) (plan : CallFrame.Plan) :=
  code.mapIdx (atSite (decision d code quiet plan))

private theorem join (d : Proc) (code quiet plan pc) :
    decision d code quiet plan pc .joinStart = d.mayRefuse (fun _ => false) pc .joinStart := by
  let may := d.mayRefuse quiet.contains
  change VacantSuffix.possible (VacantSuffix.analyze code plan may) pc .joinStart = _
  cases VacantSuffix.analyze code plan may with
  | none => simp [VacantSuffix.possible,may,Proc.mayRefuse]
  | some x =>
    simp [VacantSuffix.possible,VacantSuffix.Certificate.provesPut,VacantSuffix.put?,may,Proc.mayRefuse]

private theorem choices_at (h : choices d code old a = choices d code new b) (pc : Nat) :
    atSite (decision d code old a) pc code[pc]! = atSite (decision d code new b) pc code[pc]! := by
  by_cases here : pc < code.size
  · have same := congrArg (fun t : Array Bool => t[pc]?) h
    simpa [choices,here,getElem!_pos code pc here] using same
  rw [getElem!_neg code pc here]
  change decision d code old a pc .joinStart = decision d code new b pc .joinStart
  rw [join,join]

private def usingPolicy (c : Config) (f : Nat → Op → Bool) := {c with possible := f}

private theorem emit_eq (c : Config) (same : atSite c.possible pc c.code[pc]! = atSite other pc c.code[pc]!) :
    emit c pc x todo = emit (usingPolicy c other) pc x todo := by
  have code : (usingPolicy c other).code = c.code := rfl
  simp only [emit,code]
  cases e : c.code[pc]! <;> try rfl
  case step op y n =>
    rw [e] at same
    change c.possible pc op = other pc op at same
    simp only [same]
    rfl

private theorem visit_eq (c : Config) (eq : ∀ i, atSite c.possible i c.code[i]! = atSite other i c.code[i]!) :
    visit c summary = visit (usingPolicy c other) summary := by
  funext ⟨pc,input⟩ rest ⟨seen,rows⟩
  simp only [visit,Vive.Analysis.Worklist.Ordered.visit,expand,emit_eq c (eq pc)]
  rfl

theorem walk (eq : choices d code old a = choices d code new b) :
    walkStates p d code old a summary flag = walkStates p d code new b summary flag := by
  let c := setup p d code d.slots.toArray old a flag
  let t := setup p d code d.slots.toArray new b flag
  have same : visit c summary = visit t summary := visit_eq c (choices_at eq)
  have seed : initial c = initial t := by
    funext entry
    simp only [initial,c,t,setup]
  unfold c t at same seed
  simp only [walkStates,dispatch_eq,same,seed]

theorem flow (eq : choices d code old a = choices d code new b) :
    Check.flow p d code old a = Check.flow p d code new b := by
  simp only [Check.flow,walk eq]

def Calls (code : Array Instr) (old new : Std.HashSet String) :=
  ∀ key ts args yes no, .step (.call key ts args []) yes no ∈ code → old.contains key = new.contains key

theorem atSite_congr {f g : Nat → Op → Bool}
    (h : ∀ op yes no, ins = .step op yes no → f pc op = g pc op) :
    atSite f pc ins = atSite g pc ins := by
  cases ins <;> try rfl
  exact h _ _ _ rfl

theorem clear (d : Proc) (ok : Calls code old new) (mem : ins ∈ code) :
    atSite (d.mayRefuse old.contains) pc ins = atSite (d.mayRefuse new.contains) pc ins := by
  apply atSite_congr
  intro op y n e
  rw [e] at mem
  unfold Proc.mayRefuse
  split <;> try rfl
  exact congrArg Bool.not (ok _ _ _ y n mem)

/-- If the body has no sparse constructor, agreement on the refusal
    flags of its direct ordinary calls suffices for edge selection. -/
theorem simple {code : Array Instr} (none_ : code.any VacantSuffix.seeds = false) (ok : Calls code old new) :
    choices d code old a = choices d code new b := by
  have when_ (k m i op) : decision d code k m i op = d.mayRefuse k.contains i op := by
    simp [decision,VacantSuffix.possible,VacantSuffix.analyze,none_]
  have f (k m) : decision d code k m = d.mayRefuse k.contains := by funext i op; rw [when_]
  unfold choices
  rw [f,f]
  apply Array.ext
  · simp
  intro i hi hi'
  rw [Array.getElem_mapIdx,Array.getElem_mapIdx]
  exact clear d ok (Array.getElem_mem (by simpa using hi))

end ViveProofs.Cost.Cache.Policy
