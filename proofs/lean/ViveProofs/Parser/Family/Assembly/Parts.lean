-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Parameter
import ViveProofs.Diagnostics.Substitution.Columns

/-! Interpolated assembly has a unique lexical action at each scalar
    position. A placeholder requires a bound identifier or a value
    beginning with a decimal digit. Failed lookup or invalid value
    is reported at the opening brace in the original source. -/
namespace ViveProofs.Parser.Family
open Vive.Surface (failAt Site)
open Vive.Surface.Frame.Assembly (value)
open Vive.Surface.Frame.Substitution (interpolation)
open Grammar.Lexical (Name name_iff)
open Diagnostics.Substitution (Segment)
open Std (HashMap)

namespace Assembly

def Usable (word : String) := Name word ∨ word.front.isDigit

def Bound (env : HashMap String String) (name word : String) := interpolation env name = some word ∧ Usable word

theorem Bound.keys (h : Bound env name word) :
    env[name]? = some word ∨ env["{" ++ name ++ "}"]? = some word := by
  have hit := h.1
  cases key : env["{" ++ name ++ "}"]? with
  | none => left; simpa [interpolation,key] using hit
  | some v => right; simpa [interpolation,key] using hit

inductive Fault (env : HashMap String String) (name : String) : String → Prop
  | missing (no : interpolation env name = none) : Fault env name s!"unknown assembly parameter '{name}'"
  | invalid (got : interpolation env name = some word) (bad : ¬Usable word) :
      Fault env name s!"assembly parameter '{name}' needs an integer or identifier"

private theorem usable_iff : (Vive.Identifier.valid word || word.front.isDigit) ↔ Usable word := by
  simp only [Usable,←name_iff,Bool.or_eq_true]

theorem Bound.result (h : Bound env name word) : value path site env name = .ok word := by
  simp [value,h.1,usable_iff.mpr h.2,pure,Except.pure]; rfl

theorem Fault.result (h : Fault env name detail) : value path site env name = failAt path site "S_SYNTAX" detail := by
  cases h with
  | missing no => simp [value,no]
  | invalid got bad => simp [value,got,mt usable_iff.mp bad]; rfl

def Plain (xs : List Char) := ∀ name rest, ¬Hole xs name rest

theorem plain_iff : probe xs = none ↔ Plain xs := by
  cases h : probe xs with
  | none =>
    refine ⟨fun _ n r k => ?_,fun _ => rfl⟩
    rw [probe_iff.mpr ⟨r,k⟩] at h; cases h
  | some name =>
    obtain ⟨r,k⟩ := probe_iff.mp h
    constructor
    · intro no; cases no
    · intro miss; exact (miss _ _ k).elim

inductive Parts (path : String) (line : Nat) (env : HashMap String String) :
    Nat → List Char → Except String (List Segment) → Prop
  | end_ : Parts path line env col [] (.ok [])
  | literal (plain : Plain (c::cs)) (rest : Parts path line env (col+1) cs out) :
      Parts path line env col (c::cs) (out.map (Segment.mk [c] none :: ·))
  | parameter (hole : Hole xs name cs) (bound : Bound env name v) (rest : Parts path line env (col+(braces name).length) cs out) :
      Parts path line env col xs (out.map (Segment.mk (braces name) (some v) :: ·))
  | invalid (hole : Hole xs name cs) (bad : Fault env name detail) :
      Parts path line env col xs (failAt path (Site.atPosition line col) "S_SYNTAX" detail)

theorem Parts.exists (src : List Char) (col) : ∃ out, Parts path line env col src out := by
  cases src with
  | nil => exact ⟨_,.end_⟩
  | cons c cs =>
    cases h : probe (c::cs) with
    | none =>
      obtain ⟨_,rest⟩ := Parts.exists cs (col+1) (path:=path) (line:=line) (env:=env)
      exact ⟨_,.literal (plain_iff.mp h) rest⟩
    | some name =>
      obtain ⟨tail,hole⟩ := probe_iff.mp h
      cases lookup : interpolation env name with
      | none => exact ⟨_,.invalid hole (.missing lookup)⟩
      | some v =>
        by_cases go : Usable v
        · obtain ⟨_,rest⟩ := Parts.exists tail (col+(braces name).length) (path:=path) (line:=line) (env:=env)
          exact ⟨_,.parameter hole ⟨lookup,go⟩ rest⟩
        · exact ⟨_,.invalid hole (.invalid lookup go)⟩
termination_by src.length
decreasing_by
  · subst_vars; simp
  · have eq := congrArg List.length hole.2
    simp [braces] at eq
    subst_vars; simp; omega

end Assembly

end ViveProofs.Parser.Family
