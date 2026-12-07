-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Bodies
import ViveProofs.Diagnostics.Instructions

/-! VC-018. Recover the failure at the first instruction rejected
    by the actual resolver. A private procedure with the same name
    contributes a context note at its declaration site. -/
namespace ViveProofs.Diagnostics.Resolution
open Vive.Core Check Admission Instructions

def operand (r : Admission.Resolution) (pc : Nat) (line : Line) :=
  resolveLine r.program r.operands r.labels r.prepared.decl.body.size pc line (r.prepared.callAt pc)

def inaccessible (scope : ProcedureScope) (origin name : String) : Option String := do
  let loc ← scope.names[name]?
  if scope.locals.contains (origin,name) || scope.publics.contains name then none
  else if (scope.peerOrigins.get[(origin,name)]?).any Option.isNone then
    some (Vive.Source.ambiguousPeerMessage name)
  else some (Vive.Source.privateMemberMessage "procedure" name loc)

def context (r : Admission.Resolution) (line : Line) (cause : String) :=
  let name := ((line.words.headD "").splitOn "<").head!
  match inaccessible r.scope r.decl.origin name with
  | some note => s!"{cause}. For a procedure call, {note}"
  | none => cause

/-- Why the current PC was rejected. The `field` case identifies the
    read-only operand in a successfully resolved instruction. -/
inductive Cause (r : Admission.Resolution) (pc : Nat) (line : Line) : String → Prop
  | operand (hit : operand r pc line = .error why) : Cause r pc line (context r line why)
  | field (found : operand r pc line = .ok ins) (bad : r.readOnly? line ins = some name) :
      Cause r pc line s!"{name} is read-only"

private theorem readonly_msg (site name : String) : s!"{site}: {name} is read-only" = s!"{site}: {s!"{name} is read-only"}" := by
  apply String.ext
  change ((([] ++ site.data) ++ [':',' ']) ++ name.data) ++ _ =
    ((([] ++ site.data) ++ [':',' ']) ++ (([] ++ name.data) ++ _)) ++ []
  simp

theorem instruction_error_iff (r : Admission.Resolution) (pc : Nat) (line : Line) :
    r.instruction pc line = .error msg ↔ ∃ why, Cause r pc line why ∧ msg = s!"{line.location}: {why}" := by
  unfold Admission.Resolution.instruction
  change (do
    let ins ← atStatement r.scope r.decl.origin line (operand r pc line)
    if let some name := r.readOnly? line ins then throw s!"{line.location}: {name} is read-only"
    return ins) = (.error msg : Result Instr) ↔ _
  constructor
  · intro issue
    cases hit : operand r pc line with
    | error e =>
      rw [hit] at issue
      exact ⟨_,.operand hit,(Except.error.inj issue).symm⟩
    | ok ins =>
      cases bad : r.readOnly? line ins with
      | none => simp [hit,atStatement,Except.mapError,bind,Except.bind,pure,Except.pure,bad] at issue
      | some name =>
        simp only [hit,atStatement,Except.mapError,bind,Except.bind,bad] at issue
        exact ⟨_,.field hit bad,(Except.error.inj issue).symm.trans (readonly_msg ..)⟩
  · rintro ⟨why,cause,rfl⟩
    cases cause with
    | operand bad => rw [bad]; rfl
    | field hit bad =>
      simp only [hit,atStatement,Except.mapError,bind,Except.bind,bad]
      rw [←readonly_msg]

def initial : Array Instr := #[]

def step (r : Admission.Resolution) (built : Array Instr) (pc : Nat) (line : Line) : Result (Array Instr) := do
  return built.push (← r.instruction pc line)

def read (r : Admission.Resolution) (pc : Nat) := r.instruction pc r.decl.body[pc]!

/-- Every successful prefix has one resolved instruction per input PC.
    It retains the exact instruction produced by that PC's reader. -/
theorem prefix_result (r : Admission.Resolution)
    (done : prior (step r) r.decl.body initial n = .ok built) :
    built.size = n ∧ ∀ pc instr, built[pc]? = some instr → read r pc = .ok instr := by
  induction n generalizing built with
  | zero => cases done; simp [initial]
  | succ n ih =>
    rw [prior_next] at done
    obtain ⟨previous,accepted,added⟩ := Result.bind_ok done
    obtain ⟨width,contents⟩ := ih accepted
    obtain ⟨ins,found,eq⟩ := Result.bind_ok added
    cases eq
    refine ⟨by simp [width],?_⟩
    intro pc op member
    by_cases last : pc = n
    · subst pc
      have same : ins = op := by simpa [←width] using member
      exact same ▸ found
    · apply contents
      simpa [Array.getElem?_push,width,last] using member

/-- One-to-one PC resolution before place lowering. -/
theorem code_result (r : Admission.Resolution) (done : r.code = .ok code) :
    code.size = r.decl.body.size ∧ ∀ pc instr, code[pc]? = some instr →
      ∃ line, r.decl.body[pc]? = some line ∧ r.instruction pc line = .ok instr := by
  rw [Admission.Resolution.code,fold_eq] at done
  obtain ⟨size,found⟩ := prefix_result r done
  refine ⟨size,?_⟩
  intro pc instr hit
  have inside : pc < r.decl.body.size := by rw [←size]; exact (Array.getElem?_eq_some_iff.mp hit).1
  exact ⟨_,getElem?_pos _ pc inside,by simpa [read,getElem!_pos r.decl.body pc inside] using found pc instr hit⟩

structure At (r : Admission.Resolution) (pc : Nat) (line : Line) (built : Array Instr) (why msg : String) : Prop where
  first : Rejection (step r) r.decl.body initial pc line built msg
  cause : Cause r pc line why
  reported : msg = s!"{line.location}: {why}"

theorem error_iff (r : Admission.Resolution) :
    r.code = .error msg ↔ ∃ pc line built why, At r pc line built why msg := by
  change Elaboration.foldLines r.decl.body initial (step r) = .error msg ↔ _
  rw [fold_error_iff]
  constructor
  · rintro ⟨pc,line,built,first⟩
    have err : r.instruction pc line = .error msg := by
      have bad := first.failure
      cases hit : r.instruction pc line <;> simp [step,hit,bind,Except.bind,pure,Except.pure] at bad
      simpa using bad
    obtain ⟨why,cause,report⟩ := (instruction_error_iff ..).mp err
    exact ⟨pc,line,built,why,first,cause,report⟩
  · rintro ⟨pc,line,built,_,hit⟩
    exact ⟨pc,line,built,hit.first⟩

end ViveProofs.Diagnostics.Resolution
