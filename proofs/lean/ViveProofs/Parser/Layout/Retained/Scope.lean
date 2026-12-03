-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Owners

/-! Ambient arithmetic and the namespace are determined by the
    last visible directive of each kind before the selected header.
    Directive spellings share the physical loader's token readers. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence.LogicalSource
open Vive.Source.Rows (Row all)
open Vive.Source.Bodies (isNamespace namespacePrefix)
open Vive.Source.Comments (hidden)
open Vive.Surface.Frame (arithmeticMode?)
open Vive.Core.Result (bind_ok)

def mode? (mask : Std.HashSet Nat) (r : Row) :=
  if visible mask r then arithmeticMode? r.slice else none

def namespace? (file : String) (mask : Std.HashSet Nat) (r : Row) :=
  if visible mask r && isNamespace r.slice then (namespacePrefix file r.number r.slice).toOption else none

theorem observed (h : Scope.observe env file mask s r = .ok t) :
    t.arithmetic = (mode? mask r).getD s.arithmetic ∧ t.qualifier = (namespace? file mask r).getD s.qualifier := by
  unfold Scope.observe at h
  by_cases yes : visible mask r
  · simp only [yes,↓reduceIte,pure_bind] at h
    obtain ⟨defaults,_,h⟩ := bind_ok h
    obtain ⟨label,read,h⟩ := bind_ok h
    cases h
    simp only [mode?,namespace?,yes,↓reduceIte,Bool.true_and,true_and]
    split at read <;> simp_all [Except.toOption]
  · simp only [if_neg yes] at h
    cases h
    simp [mode?,namespace?,yes]

private theorem last (step : Scope → Row → Except String Scope) (field : Scope → α) (set_ : Row → Option α)
    (effect : ∀ {s r t}, step s r = .ok t → field t = (set_ r).getD (field s))
    (rows : List Row) (ok : rows.foldlM step s = .ok t) :
    field t = (rows.reverse.findSome? set_).getD (field s) := by
  induction rows generalizing s with
  | nil => cases ok; rfl
  | cons r rows ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨state,one,many⟩ := bind_ok ok
    rw [ih many,effect one,List.reverse_cons,List.findSome?_append]
    cases rows.reverse.findSome? set_ <;> cases eq : set_ r <;> simp [List.findSome?,eq]

theorem previous (h : preceding schemas env file mask rows = .ok scope) :
    scope.arithmetic = (rows.toList.reverse.findSome? (mode? mask)).getD .checked ∧
      scope.qualifier = (rows.toList.reverse.findSome? (namespace? file mask)).getD "" := by
  unfold preceding at h
  obtain ⟨ls,_,h⟩ := bind_ok h
  dsimp only at h
  rw [←Array.foldlM_toList] at h
  exact ⟨last (Scope.observe env file mask) Scope.arithmetic (mode? mask) (fun hit => (observed hit).1) _ h,
    last (Scope.observe env file mask) Scope.qualifier (namespace? file mask) (fun hit => (observed hit).2) _ h⟩

def prior (text : String) (n : Nat) := (all text).extract 0 (n-1)
def ambient (text : String) (n : Nat) := ((prior text n).toList.reverse.findSome? (mode? (hidden text))).getD .checked
def prefixAt (file text : String) (n : Nat) :=
  ((prior text n).toList.reverse.findSome? (namespace? file (hidden text))).getD ""

theorem preceding_source (h : preceding schemas env file (hidden text) (prior text n) = .ok scope) :
    scope.arithmetic = ambient text n ∧ scope.qualifier = prefixAt file text n := previous h

end ViveProofs.Parser.Layout.Retained
