-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Layout.Static.Binding

/-! A binding supplies one token through its enclosing block.
    A true Boolean condition selects the indented body. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (Directive read)

def Header (codes : Frame.Family.Scope) (path : String) (ts : Array Token) (i : Nat) (kind : Directive) (first : Nat) :=
  if Frame.FamilyDirective.operation ts i = "let" then
    ∃ key text, Binding (Thunk.pure (.ok codes.codes)) path ts i key text first ∧ kind = .family {names := #[key], rows := #[#[text]]}
  else if ts[i+1]!.text = "if" then
    ∃ n, LineValue (Thunk.pure (.ok codes.codes)) path ts ts[i]!.toSite (i+2) n first ∧
      n.boolean ∧ kind = .condition (some (n.number != 0))
  else if ts[i+1]!.text = "else" then
    kind = .condition none ∧ first = i+2
  else ∃ selection t, Family.Header (some codes) {path,tokens:=ts,pos:=i} selection t (ts[i+1]!.text == "expand") ∧
    kind = .family selection ∧ first = t.pos

theorem header_iff : read codes path ts i = .ok (kind,first) ↔ Header codes path ts i kind first := by
  unfold Frame.Logical.Static.read Header
  by_cases bind_ : Frame.FamilyDirective.operation ts i = "let"
  · simp only [beq_iff_eq,bind_,↓reduceIte,bind_result,Prod.exists,binding_iff,pure,Except.pure,
      Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨key,text,_,b,rfl,rfl⟩; exact ⟨key,text,b,rfl⟩
    · rintro ⟨key,text,b,rfl⟩; exact ⟨key,text,_,b,rfl,rfl⟩
  simp only [if_neg (mt beq_iff_eq.mp bind_),if_neg bind_,pure_bind]
  by_cases cond : ts[i+1]!.text = "if"
  · simp only [beq_iff_eq,cond,↓reduceIte,bind_result,Prod.exists,atLine_iff,pure,Except.pure,
      condition_iff,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨n,_,v,_,⟨b,rfl⟩,rfl,rfl⟩; exact ⟨n,v,b,rfl⟩
    · rintro ⟨n,v,b,rfl⟩; exact ⟨n,_,v,_,⟨b,rfl⟩,rfl,rfl⟩
  simp only [beq_iff_eq,cond,↓reduceIte,pure_bind]
  by_cases alt : ts[i+1]!.text = "else"
  · simp only [if_pos alt,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    simp only [eq_comm]
  · simp only [if_neg alt]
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
  · obtain ⟨_,_,val,_⟩ := h; exact val.progress
  split at h
  · obtain ⟨_,v,_⟩ := h
    exact Nat.lt_of_lt_of_le (by omega) v.1.forward
  split at h
  · rw [h.2]; omega
  · obtain ⟨_,t,got,_,rfl⟩ := h
    exact Nat.lt_of_lt_of_le (show i < i+5 by omega) got.span.2

theorem Header.family (h : Header codes path ts i (.family f) first) (loop : Frame.FamilyDirective.operation ts i ≠ "let") :
    ∃ t, Family.Header (some codes) {path,tokens:=ts,pos:=i} f t (ts[i+1]!.text == "expand") ∧ first = t.pos := by
  rw [Header,if_neg loop] at h
  split at h
  · simp at h
  split at h
  · simp at h
  · obtain ⟨s,t,got,eq,rfl⟩ := h
    cases Directive.family.inj eq
    exact ⟨_,got,rfl⟩

end ViveProofs.Parser.Layout.Static
