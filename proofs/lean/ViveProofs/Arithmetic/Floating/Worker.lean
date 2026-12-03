-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Sequence
import Vive.Core.Reference.FrameOccupancy.Composition
import ViveProofs.Surface.Frontend

/-!
# Selected workers composed of floating-point instructions

The file reader retains the ordinary frontend and root-selection
certificate. Its worker certificate supplies a sequence of scalar
operations matched against the selected graph. For every tuple of
well-shaped parameters, `Worker.exec` gives a terminating evaluation
with the mathematical result of each instruction. This includes the
refusal return when a raw word fails a binary32 import.

The procedure reader can also be applied directly to an individual
worker of a selected graph. Its proof uses the declared argument types
at entry and propagates only facts established by actual writes.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

open Vive.Core Vive.Core.Reference
open FrameOccupancy.Composition (Facts Matches layout)
namespace Sequence

/-- Only live input parameters supply facts at entry. -/
def entry (rs : List Record) (q : CheckedProc) : Facts :=
  Array.ofFn fun i : Fin q.decl.slots.length => match q.decl.args[i.val]? with
    | some a => if a.live then .data (layout rs a.ty) else .unknown
    | none => .unknown

theorem matches_entry (supplied : FrameOccupancy.Composition.Inputs rs q.decl args) :
    Matches rs args (entry rs q) (entrySlots q args) := by
  refine ⟨by simp [entry, Proc.slots, entrySlots, supplied.arity], fun i => ?_⟩
  by_cases inside : i < (entry rs q).size
  · rw [getElem!_pos (entry rs q) i inside]
    simp only [entry, Array.getElem_ofFn]
    cases h : q.decl.args[i]? with
    | none => trivial
    | some a =>
      by_cases live : a.live <;> simp only [live, ↓reduceIte]
      · obtain ⟨v, stored, typed⟩ := supplied.stored i a h live
        refine ⟨v, ?_, typed⟩
        have inArgs : i < args.size := supplied.arity.symm ▸ (List.getElem?_eq_some_iff.mp h).1
        simpa only [CallInventory.value_eq_join, entrySlots, Array.getElem?_append_left inArgs] using stored
      · trivial
  · rw [getElem!_neg (entry rs q) i inside]
    trivial

structure Worker (rs : List Record) (q : CheckedProc) where
  actions : List Action
  path : Path q rs 0 (entry rs q) actions

def certify (rs : List Record) (q : CheckedProc) : Option (Worker rs q) := do
  let seen ← read q rs q.code.size 0 (entry rs q)
  return ⟨seen.val, seen.property⟩

/-- Exact arithmetic determines a complete interpreter result for
    every physical input tuple satisfying the declared contract. -/
theorem Worker.exec (w : Worker p.records q) (argsOK : FrameOccupancy.Composition.Inputs p.records q.decl args) :
    ∃ ok out, Evaluation Prediction.reference w.actions (entrySlots q args) ok out ∧
      ∀ extra, Machine.exec p policy (extra + w.actions.length + 1) (Machine.frame q args) [] mem =
        .ok (.returned ok out, mem) := by
  obtain ⟨ok, out, ev⟩ := w.path.total (matches_entry argsOK)
  exact ⟨ok, out, ev, w.path.exec ev⟩

/-- The interpreter returns exactly the mathematical result for any
    fuel at least one larger than the number of operations. -/
theorem Worker.exec_iff (w : Worker p.records q) (argsOK : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (fuel : w.actions.length < n) :
    Machine.exec p policy n (Machine.frame q args) [] mem = .ok (.returned ok out, final) ↔
      Evaluation Prediction.reference w.actions (entrySlots q args) ok out ∧ final = mem := by
  obtain ⟨a, s, ev, ran⟩ := w.exec (policy := policy) (mem := mem) argsOK
  rw [show n = (n - w.actions.length - 1) + w.actions.length + 1 by omega, ran]
  constructor
  · intro h
    cases h
    exact ⟨ev, rfl⟩
  · rintro ⟨other, rfl⟩
    obtain ⟨rfl, rfl⟩ := ev.unique other
    rfl

theorem Worker.completion_iff (w : Worker p.records q) :
    Completion p policy oracle (Machine.frame q args) [] mem host result final state ↔
      ∃ ok out, Evaluation Prediction.permitted w.actions (entrySlots q args) ok out ∧
        result = .returned ok out ∧ final = mem ∧ state = host :=
  w.path.completion_iff

structure FileCertificate (files : Vive.Source.Files) (name : String) where
  translation : ViveProofs.Surface.Translation files name
  proc : CheckedProc
  selected : translation.selected.graph.findProc? name = some proc
  worker : Worker translation.selected.graph.records proc

def certifyFile (files : Vive.Source.Files) (name : String) : Result (FileCertificate files name) := do
  let tr ← ViveProofs.Surface.certify files name
  match selected : tr.selected.graph.findProc? name with
  | none => throw s!"missing selected worker '{name}'"
  | some proc =>
    let some w := certify tr.selected.graph.records proc
      | throw s!"'{name}' requires a linear floating-point sequence"
    return ⟨tr, proc, selected, w⟩

end Sequence

end ViveProofs.Arithmetic.Floating
