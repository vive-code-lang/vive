-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Defined

/-!
# Recognizing a constructed physical record

A tuple constructed by the lexical expression is present when
every field is present. The checker recovers its exact arity,
including a stored tag, before projecting its fields.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

inductive Extent where
  | unknown
  | live
  | fields (size : Nat)
  deriving DecidableEq

def Extent.has (v : Option Value) : Extent → Prop
  | .unknown => True
  | .live => ∃ x, v = some x
  | .fields n => ∃ fields, v = some (Value.record fields) ∧ fields.length = n

theorem Extent.present (claim : Extent.has v e) (notEmpty : e ≠ .unknown) : ∃ x, v = some x := by
  cases e with
  | unknown => contradiction
  | live => exact claim
  | fields _ => obtain ⟨_,got,_⟩ := claim; exact ⟨_,got⟩

def declared (facts : Clause Atom) (t : Atom) : Extent :=
  match facts.find? (fun f => decide (f.term = t)) with
  | some ⟨_,.packed n⟩ => .fields n
  | some ⟨_,.host ..⟩ | some ⟨_,.nominal _⟩ | some ⟨_,.word _⟩ => .live
  | _ => .unknown

private theorem leaves (known_ : Clause.holds facts owner (Atom.value env)) :
    Extent.has (Atom.value env t) (declared facts t) := by
  unfold declared
  cases hit : facts.find? (fun f => decide (f.term = t)) with
  | none => trivial
  | some f =>
    obtain ⟨val,kind⟩ := f
    have same : val = t := by simpa using List.find?_some hit
    subst val
    have h := known_ _ (List.mem_of_find?_eq_some hit)
    cases kind with
    | packed => exact h
    | vacant => trivial
    | host | nominal | word => obtain ⟨_,got,_⟩ := h; exact ⟨_,got⟩

def extent (facts : Clause Atom) (tests : Marked.Facts) : Atom → Extent
  | .emptyRecord => .fields 0
  | .consField h tail =>
    if extent facts tests h = .unknown then .unknown else
      match extent facts tests tail with | .fields n => .fields (n+1) | _ => .unknown
  | .alternative _ value => if extent facts tests value = .unknown then .unknown else .fields 2
  | .reference value => if extent facts tests value = .unknown then .unknown else .live
  | other => if defined tests other then .live else declared facts other

private theorem simple (tests_ : Marked.Holds env tests) (fields : Clause.holds facts owner (Atom.value env)) :
    Extent.has (Atom.value env t) (if defined tests t then .live else declared facts t) := by
  split
  · rename_i ok
    obtain ⟨_,value⟩ := defined_word tests_ ok
    exact ⟨_,value⟩
  · exact leaves fields

theorem describes (tests_ : Marked.Holds env tests) (fields : Clause.holds facts owner (Atom.value env)) :
    Extent.has (Atom.value env t) (extent facts tests t) := by
  induction t with
  | emptyRecord => exact ⟨[],rfl,rfl⟩
  | consField h tail head rest =>
    simp only [extent]
    split
    · trivial
    rename_i live
    cases kind : extent facts tests tail <;> try trivial
    rw [kind] at rest
    obtain ⟨x,hit⟩ := Extent.present head live
    obtain ⟨ys,read,arity⟩ := rest
    exact ⟨x::ys,by simp [Atom.value,hit,read],by simp [arity]⟩
  | alternative tag val ih =>
    simp only [extent]
    split
    · trivial
    rename_i ok
    obtain ⟨x,hit⟩ := Extent.present ih ok
    exact ⟨[.word tag,x],by simp [Atom.value,hit],rfl⟩
  | reference val ih =>
    simp only [extent]
    split
    · trivial
    rename_i ok
    obtain ⟨x,hit⟩ := Extent.present ih ok
    exact ⟨.reference x,by simp [Atom.value,hit]⟩
  | _ => exact simple tests_ fields

end Vive.Compiler.Correspondence.Lexical.Owned.Results
