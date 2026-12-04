-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Budget
import Vive.Core.Check.Origin
import ViveProofs.Typing.Allocation

/-! The post-SSA argument inventory measures the pre-SSA plan of the actual admission that produced it. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

open ViveProofs.Typing.Allocation (Allocates)
open Admission (Origin)
open Result

private theorem slot_eq (name : String) (view : ReadMap) (ins : Instr) : slots name (view.instruction ins) = slots name ins := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl
  case call => simp only [ReadMap.instruction,ViveProofs.Typing.Allocation.map_call,slots]

private theorem operands_eq (alloc : Allocates raw code) (name : String) : operands (name,raw) = operands (name,code) := by
  have eq : code.map (slots name) = raw.map (slots name) := by
    apply Array.ext_getElem?
    intro i
    obtain ⟨view,hit⟩ := alloc i
    simp only [Array.getElem?_map,hit]
    cases raw[i]? <;> simp [slot_eq]
  have obs := congrArg (fun xs => xs.toList.flatten) eq.symm
  change (raw.toList.map (slots name)).flatten = (code.toList.map (slots name)).flatten
  simpa using obs

private def emittedRow (q : CheckedProc) := (q.decl.name,q.code)
private def storedRow (b : Admission.Body) := (b.decl.name,b.code)

private theorem emitted_eq (q : CheckedProc) : emittedRow (Admission.undecorated q) = emittedRow q := rfl

private theorem inventory {o : Origin} (paid : o.Produces source mode except_ p) : published p = published o.raw := by
  have same := (Admission.inherit_undecorated (ByteLiterals.intern o.raw)).trans (Admission.intern_undecorated o.raw)
  rw [←paid.image] at same
  have v := congrArg (List.map emittedRow) same
  simp only [List.map_map,Function.comp_def,emitted_eq] at v
  exact v

private theorem profile {c : Admission.Bodies} (ok : c.inspect excluded (.ok b) = .ok q) :
    operands (storedRow b) = operands (emittedRow q) ∧ b.code.size = q.code.size := by
  obtain ⟨name,graph,_⟩ := Admission.Bodies.inspection ok
  have read_ : Allocates b.code q.code := by
    rw [CheckedProc.code,graph]
    exact ViveProofs.Typing.Allocation.built _ _ _ _
  unfold storedRow emittedRow
  rw [name]
  exact ⟨operands_eq read_ _,read_.size.symm⟩

private theorem batch (c : Admission.Bodies) {xs : List (Result Admission.Body)} (ok : xs.mapM (c.inspect excluded) = .ok out) :
    let start := (xs.filterMap Except.toOption).map storedRow
    let dest := out.map emittedRow
    uses start = uses dest ∧ longest start = longest dest := by
  dsimp only
  induction xs generalizing out with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,one,rest⟩ := bind_ok ok
    obtain ⟨_,tail_,stop⟩ := bind_ok rest
    cases stop
    cases x
    · contradiction
    obtain ⟨a,n⟩ := profile one
    obtain ⟨aa,ns⟩ := ih tail_
    have calls := congr (congrArg List.append a) aa
    have longest_ := congr (congrArg max n) ns
    exact ⟨calls,longest_⟩

/-- The operand occurrences and maximum body size of the actual
    source batch are preserved by allocation and publication. -/
theorem issued {o : Origin} (ok : o.Produces src mode ex p) :
    let rows := candidates (prepared o.batch)
    uses rows = uses (published p) ∧ longest rows = longest (published p) := by
  rw [inventory ok]
  exact batch o.batch ok.bodies

def Given (o : Origin) (p : Checked) :=
  let xs := prepared o.batch
  let output := published p
  Accounted (original o.raw.methods xs) (xs.flatMap Admission.Body.needs) (uses output).length (longest output)
    o.batch.framePlan.get

theorem origin {o : Origin} (ok : o.Produces src mode ex p) : Given o p := by
  obtain ⟨calls,span⟩ := issued ok
  simp only [Given,←calls,←span]
  exact preparation ..

/-- The plan used to admit the program has the same cost bounds as
    planning from the final graph, with both measured on that graph. -/
theorem checked (accept : Vive.Core.check src = .ok p) :
    ∃ o : Origin, o.Produces src false {} p ∧ Given o p := by
  obtain ⟨o,ok⟩ := check_bodies accept
  exact ⟨o,ok,origin ok⟩

theorem rechecked {img : KeyLower.ConcreteImage} (accept : img.recheck = .ok p) :
    ∃ o : Origin, o.Produces img.program true img.excludedFaults p ∧ Given o p := by
  obtain ⟨o,ok⟩ := img.recheck_bodies accept
  exact ⟨o,ok,origin ok⟩

end ViveProofs.Cost.Preservation
