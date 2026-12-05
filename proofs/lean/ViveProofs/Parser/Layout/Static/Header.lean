-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Layout.Rendering

/-! The first token after a static directive follows its optional
    negation and Boolean literal, or its entire family selection. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (Directive read)

def Negated (ts : Array Token) (i : Nat) := ts[i+2]!.text == "!"
def FlagIndex (ts : Array Token) (i : Nat) := i + if Negated ts i then 3 else 2

def Header (codes : Frame.Family.Scope) (path : String) (ts : Array Token) (i : Nat) (kind : Directive) (first : Nat) :=
  if ts[i+1]!.text = "if" then
    let p := FlagIndex ts i
    first = p+1 ∧
      ((ts[p]!.text = "true" ∧ kind = .condition (!Negated ts i)) ∨
       (ts[p]!.text = "false" ∧ kind = .condition (Negated ts i)))
  else ∃ selection t, Family.Header (some codes) {path,tokens:=ts,pos:=i} selection t (ts[i+1]!.text == "expand") ∧
    kind = .family selection ∧ first = t.pos

theorem header_iff : read codes path ts i = .ok (kind,first) ↔ Header codes path ts i kind first := by
  unfold Frame.Logical.Static.read Header
  by_cases cond : ts[i+1]!.text = "if"
  · have yes_ : (ts[i+1]!.text == "if") = true := beq_iff_eq.mpr cond
    simp only [yes_,cond,↓reduceIte]
    let p := FlagIndex ts i
    let neg := Negated ts i
    change (do
      let value ← match ts[p]!.text with
        | "true" => pure true | "false" => pure false
        | _ => failAt path ts[p]!.toSite "S_SYNTAX" "static if expects true or false"
      pure (Directive.condition (value != neg),p+1)) = .ok (kind,first) ↔
      first = p+1 ∧ ((ts[p]!.text = "true" ∧ kind = .condition (!neg)) ∨
        (ts[p]!.text = "false" ∧ kind = .condition neg))
    by_cases yes : ts[p]!.text = "true"
    · cases neg <;> simp [yes,pure,Except.pure,bind,Except.bind,eq_comm,and_comm]
    by_cases no : ts[p]!.text = "false"
    · cases neg <;> simp [no,pure,Except.pure,bind,Except.bind,eq_comm,and_comm]
    · simp [yes,no,failAt,bind,Except.bind]
  · simp only [beq_iff_eq,cond,↓reduceIte,pure_bind]
    rw [bind_result]
    constructor
    · rintro ⟨⟨f,t⟩,got,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
      exact ⟨_,_,Family.header_iff.mp (finish_iff.mp got),rfl,rfl⟩
    · rintro ⟨f,t,got,rfl,rfl⟩
      exact ⟨(f,t),finish_iff.mpr (Family.header_iff.mpr got),rfl⟩

theorem Header.progress (h : Header codes path ts i kind first) : i < first := by
  unfold Header at h
  split at h
  · rw [h.1]
    unfold FlagIndex
    omega
  · obtain ⟨_,t,got,_,rfl⟩ := h
    exact Nat.lt_of_lt_of_le (show i < i+5 by omega) got.span.2

theorem Header.family (h : Header codes path ts i (.family f) first) :
    ∃ t, Family.Header (some codes) {path,tokens:=ts,pos:=i} f t (ts[i+1]!.text == "expand") ∧ first = t.pos := by
  unfold Header at h
  split at h
  · rcases h.2 with ⟨_,bad⟩ | ⟨_,bad⟩ <;> cases bad
  · obtain ⟨s,t,got,eq,rfl⟩ := h
    cases Directive.family.inj eq
    exact ⟨_,got,rfl⟩

end ViveProofs.Parser.Layout.Static
