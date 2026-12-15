-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Flow.Image
import ViveProofs.Renderer.Floating.Flow.Initial
import ViveProofs.Renderer.Words.Narrow

/-!
# Word expressions in a floating worker's physical store

The unsigned value of each input comes from its logical word slot
or literal. The common word-expression lemma interprets the parsed
expression using these operand values. A destination write preserves
the complete physical relation, including all neighboring IEEE slots.
A conditional jump selects the same label as the Core comparison.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Native Reference
open Vive.C.Floating (Worker Fragment Platform)
open Vive.C.Scalar (Variable Address Store)
open Native.FloatingC.Flow (Places homes)
open Native.ScalarC.Workers (Formula)
open Arithmetic.Floating (read_word_iff)
open Renderer.Workers (WordVal)

variable {w : Worker} {vs : Places} {addr : Address} {store : Store} {slots : Slots} {form : Formula}

theorem arg {arg : Arg} (obj : Space vs addr store slots) (actual : (homes vs).arg arg = some e)
    (read : readArg slots arg = .ok v) : WordVal (lookup addr store) e v := by
  obtain ⟨_, emitted, val⟩ := obj.word ((read_word_iff ..).mp read) (by
    rintro i rfl
    cases hit : vs i
    · simp [ScalarC.Homes.arg,homes,hit] at actual
    · rfl)
  cases Option.some.inj (emitted.symm.trans actual)
  exact val

theorem exactWord {get : Vive.C.Scalar.Lookup} (ops : Words.OperandValues (homes vs) get slots form)
    (expression : FloatingC.Flow.Exact vs form e) (value : Words.value slots form = .ok n) :
    ∃ t, Eval get e t n.toNat := by
  rcases expression with wide | expanded | mask
  · exact Words.formula_eval_of ops wide value
  · exact ⟨.u64,Words.expanded_eval_of ops expanded value⟩
  · exact ⟨.u32,Words.Narrow.mask_eval_of (fun a h _ _ hit val => ⟨.u64,ops a h hit val⟩) mask value⟩

theorem assign (obj : Space vs addr store slots) (apart : Separate (homes vs) addr dst) (place : vs dst = some var)
    (type_ : var.ty = .u64) (small : WordNarrow.Frame q slots) (expression : FloatingC.Flow.Computation q vs form e) (value : Words.value slots form = .ok n)
    (site : w.fetch label = some (FloatingC.Flow.assignment var e next)) :
    ∃ after, w.step host addr ⟨label, store⟩ = .running ⟨Vive.C.label next, after⟩ ∧
      Space vs addr after (slots.set! dst (some (.word n))) := by
  obtain ⟨cell, exists_, kind, writable⟩ := obj.allocated place
  have ops : Words.OperandValues (homes vs) (lookup addr store) slots form := fun _ _ {_ _} => arg obj
  have computed_ : ∃ t, Eval (lookup addr store) e t n.toNat := by
    cases expression with
    | exact_ eq => exact exactWord ops eq value
    | narrowed bounds eq =>
      exact Words.Narrow.narrow_eval_with (fun hit got => small.read bounds hit got)
        (fun a h _ _ hit val => ⟨.u64,ops a h hit val⟩) eq value
  obtain ⟨t, eval⟩ := computed_
  let f : Fragment := ⟨none, var.place, .integer e, Vive.C.label next⟩
  have computed : Performs host (lookup addr store) f.rhs f.branch "" .u64 (some (.word n)) :=
    .assign rfl eval rfl
  have ran := Performs.exec computed exists_ (kind.trans type_) writable
  refine ⟨install addr store var.place (some (.word n)), ?_, obj.install apart place type_ rfl⟩
  change w.fetch label = some (.transfer f) at site
  simp only [Worker.step, site, ran]
  rfl

theorem test (obj : Space vs addr store slots)
    (lhs : (homes vs).arg x = some a) (rhs : (homes vs).arg y = some b)
    (left : readArg slots x = .ok u) (right : readArg slots y = .ok v)
    (site : w.fetch label = some (FloatingC.Flow.branch cmp a b yes no)) :
    w.step host addr ⟨label, store⟩ = .running ⟨Vive.C.label (if cmp.eval u v then yes else no), store⟩ := by
  have eval := Words.cmp cmp (arg obj lhs left) (arg obj rhs right)
  unfold Test at eval
  simp only [Worker.step, site, FloatingC.Flow.branch, Vive.C.Floating.redirect]
  rw [eval]
  cases cmp.eval u v <;> rfl

end ViveProofs.Renderer.Floating.Flow
