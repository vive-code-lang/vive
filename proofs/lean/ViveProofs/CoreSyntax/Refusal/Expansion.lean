-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow

/-! Expansion of a final standalone question mark. A common ordinary
    refusal target is either the first existing refusal return or one
    added after the original body, located at its first request. -/
namespace ViveProofs.CoreSyntax.Refusal
open Vive.Core
open Check (expandRefusals refusalLabel refusalRequest)

def Operator (words : List String) := words.headD "" ∉ ["return","fault","jump","branch"]

def Request (ln : Line) := Operator ln.words ∧ ∃ args, ln.words = args ++ ["?"]

def Requested (d : Proc) := ∃ ln ∈ d.body, Request ln

def FirstRequest (d : Proc) (ln : Line) := Request ln ∧ ∃ i, ∃ hi : i < d.body.size,
  d.body[i] = ln ∧ ∀ j (earlier : j < i), ¬Request d.body[j]

def FirstReturn (d : Proc) (pc : Nat) := ∃ fit : pc < d.body.size, d.body[pc].words = ["return","err"] ∧
  ∀ i (earlier : i < pc), d.body[i].words ≠ ["return","err"]

def Missing (d : Proc) := ∀ ln ∈ d.body, ln.words ≠ ["return","err"]

private def returns (ln : Line) := ln.words == ["return","err"]

theorem asks_iff : refusalRequest ln ↔ Request ln := by
  unfold refusalRequest Request Operator
  cases ln.words with
  | nil => simp
  | cons w ws => split <;> simp_all [List.getLast?_eq_some_iff]

private theorem absence : d.body.find? refusalRequest = none ↔ ¬Requested d := by
  simp [Array.find?_eq_none,Requested,← asks_iff]

private theorem first_request : d.body.find? refusalRequest = some ln ↔ FirstRequest d ln := by
  simp only [Array.find?_eq_some_iff_getElem,FirstRequest,← asks_iff, Bool.not_eq_true',Bool.eq_false_iff]

private theorem first_return : d.body.findIdx? returns = some pc ↔ FirstReturn d pc := by
  simp [Array.findIdx?_eq_some_iff_getElem,FirstReturn,returns]

private theorem no_return : d.body.findIdx? returns = none ↔ Missing d := by
  simp [Array.findIdx?_eq_none_iff,Missing,returns]

def rewrite (ln : Line) :=
  if refusalRequest ln then {ln with content := ln.words.dropLast ++ ["else",refusalLabel]} else ln

theorem rewrite_same (h : ¬Request ln) : rewrite ln = ln := by
  rw [rewrite,if_neg (mt asks_iff.mp h)]

theorem rewrite_words (asked : Request ln) (req : ln.words = args ++ ["?"]) :
    rewrite ln = {ln with content := args ++ ["else",refusalLabel]} := by
  rw [rewrite,if_pos (asks_iff.mpr asked),req]
  simp

def errorLine (first : Line) : Line := {location := first.location,content := ["return","err"]}

inductive Expanded (d : Proc) : Proc → Prop where
  | idle (no : ¬ Requested d) : Expanded d d
  | reused (need : Requested d) (existing : FirstReturn d pc) :
      Expanded d {d with body := d.body.map rewrite, labels := (refusalLabel,pc) :: d.labels}
  | appended (first : FirstRequest d ln) (missing : Missing d) :
      Expanded d {d with body := (d.body.map rewrite).push (errorLine ln), labels := (refusalLabel,d.body.size) :: d.labels}

private theorem expand (d : Proc) : expandRefusals d =
    match d.body.find? refusalRequest with
    | none => d
    | some ln =>
      let target := d.body.findIdx? returns
      let body := d.body.map rewrite
      {d with labels := (refusalLabel,target.getD d.body.size) :: d.labels
              body := if target.isSome then body else body.push (errorLine ln)} := by
  simp only [expandRefusals, Id.run, Id.pure_eq]
  cases d.body.find? refusalRequest <;> rfl

theorem expanded (d : Proc) : Expanded d (expandRefusals d) := by
  rw [expand]
  cases req : d.body.find? refusalRequest with
  | none => exact .idle (absence.mp req)
  | some ln =>
    cases target : d.body.findIdx? returns with
    | none => exact .appended (first_request.mp req) (no_return.mp target)
    | some pc =>
      have need : Requested d := by
        obtain ⟨mark,i,bound,eq,_⟩ := first_request.mp req
        exact ⟨ln,Array.mem_iff_getElem.mpr ⟨i,bound,eq⟩,mark⟩
      exact .reused need (first_return.mp target)

theorem expand_iff : expandRefusals d = out ↔ Expanded d out := by
  constructor
  · rintro rfl
    exact expanded d
  · intro h
    rw [expand]
    cases h with
    | idle no => rw [absence.mpr no]
    | reused need existing =>
      rw [first_return.mpr existing]
      cases req : d.body.find? refusalRequest with
      | none => exact (absence.mp req need).elim
      | some ln => rfl
    | appended first missing => rw [first_request.mpr first,no_return.mpr missing]; rfl

end ViveProofs.CoreSyntax.Refusal
