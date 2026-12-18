-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Layout.Static.Binding

/-! A binding supplies one token through its enclosing block.
    A true Boolean condition selects the indented body. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (Directive)

def read := Frame.Logical.Static.read

/-- Table rows have their own bracket layout. Other selectors end on the
    same logical line as the directive. -/
def SelectionSpan (ts : Array Token) (i last : Nat) :=
  ts[last]!.text = "]" ∨ ts[i]!.line = ts[last]!.line ∨ ∃ k, last < k ∧ Span ts (fun j => j ≤ last) ts[i]!.line 0 i k

private theorem selectionSpan_iff : (ts[last]!.text == "]" || Frame.Logical.Rows.reaches ts i last 0) ↔
    SelectionSpan ts i last := by
  simp only [Bool.or_eq_true,reaches_iff,beq_iff_eq,SelectionSpan]

def Header (codes : Frame.Family.Scope) (path : String) (ts : Array Token) (i : Nat) (kind : Directive) (first : Nat) :=
  let view := Frame.Logical.selectorView ts i
  ts.all (·.lexical) i (if ts[i+2]?.any (·.text == ":=") then i+3 else i+2) ∧
  if Frame.FamilyDirective.operation ts i = "let" then
    ∃ key text stop, Binding codes.constants path view.tokens view.start key text stop ∧
      kind = .family {names := #[key], rows := #[#[text]]} ∧ first = stop+view.offset
  else if ts[i+1]!.text = "if" then
    ∃ n stop, LineValue codes.constants path view.tokens ts[i]!.toSite (view.start+2) n stop ∧
      n.boolean ∧ kind = .condition (some (n.number != 0)) ∧ first = stop+view.offset
  else if ts[i+1]!.text = "else" then
    kind = .condition none ∧ first = i+2
  else ∃ selection t, Family.Header (some codes) {path,tokens:=view.tokens,pos:=view.start} selection t (ts[i+1]!.text == "expand") ∧
    SelectionSpan ts i (t.pos+view.offset-1) ∧ kind = .family selection ∧ first = t.pos+view.offset

theorem header_iff : read codes path ts i = .ok (kind,first) ↔ Header codes path ts i kind first := by
  rw [read, Frame.Logical.Static.read]
  unfold Header
  rw [bind_result,exists_and_right]
  apply and_congr
  · unfold Frame.FamilyDirective.requireLexical
    split <;> simp_all [failAt]
  by_cases bind_ : Frame.FamilyDirective.operation ts i = "let"
  · simp only [beq_iff_eq,bind_,↓reduceIte,bind_result,Prod.exists,binding_iff,pure,Except.pure,
      Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨key,text,n,b,rfl,rfl⟩; exact ⟨key,text,n,b,rfl,rfl⟩
    · rintro ⟨key,text,n,b,rfl,rfl⟩; exact ⟨key,text,n,b,rfl,rfl⟩
  simp only [if_neg (mt beq_iff_eq.mp bind_),if_neg bind_,pure_bind]
  by_cases cond : ts[i+1]!.text = "if"
  · simp only [beq_iff_eq,cond,↓reduceIte,bind_result,Prod.exists,atLine_iff,pure,Except.pure,
      condition_iff,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨n,j,v,_,⟨b,rfl⟩,rfl,rfl⟩; exact ⟨n,j,v,b,rfl,rfl⟩
    · rintro ⟨n,j,v,b,rfl,rfl⟩; exact ⟨n,j,v,_,⟨b,rfl⟩,rfl,rfl⟩
  simp only [beq_iff_eq,cond,↓reduceIte,pure_bind]
  by_cases alt : ts[i+1]!.text = "else"
  · simp only [if_pos alt,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    simp only [eq_comm]
  · simp only [if_neg alt]
    rw [bind_result]
    constructor
    · rintro ⟨⟨f,t⟩,got,eq⟩
      dsimp only at eq
      split at eq
      · rename_i line
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
        exact ⟨_,_,Family.header_iff.mp (finish_iff.mp got),selectionSpan_iff.mp line,rfl,rfl⟩
      · cases eq
    · rintro ⟨f,t,got,line,rfl,rfl⟩
      refine ⟨(f,t),finish_iff.mpr (Family.header_iff.mpr got),?_⟩
      dsimp only
      rw [if_pos (selectionSpan_iff.mpr line)]
      rfl

theorem view_progress (ts : Array Token) (i : Nat) :
    i ≤ (Frame.Logical.selectorView ts i).start + (Frame.Logical.selectorView ts i).offset := by
  unfold Frame.Logical.selectorView
  simp only [Id.run]
  repeat' first | (simp <;> omega) | split

theorem Header.progress (h : Header codes path ts i kind first) : i < first := by
  have initial := view_progress ts i
  unfold Header at h
  obtain ⟨_,h⟩ := h
  split at h
  · obtain ⟨_,_,_,val,_,rfl⟩ := h
    have before := val.progress
    omega
  split at h
  · obtain ⟨_,_,v,_,_,rfl⟩ := h
    have bound := v.1.forward
    omega
  split at h
  · rw [h.2]; omega
  · obtain ⟨_,t,got,_,_,rfl⟩ := h
    have before : (Frame.Logical.selectorView ts i).start+5 ≤ t.pos := got.span.2
    omega

theorem Header.family (h : Header codes path ts i (.family f) first) (loop : Frame.FamilyDirective.operation ts i ≠ "let") :
    let view := Frame.Logical.selectorView ts i
    ∃ t, Family.Header (some codes) {path,tokens:=view.tokens,pos:=view.start} f t (ts[i+1]!.text == "expand") ∧
      first = t.pos+view.offset := by
  rw [Header,if_neg loop] at h
  obtain ⟨_,h⟩ := h
  split at h
  · simp at h
  split at h
  · simp at h
  · obtain ⟨s,t,got,_,eq,rfl⟩ := h
    cases Directive.family.inj eq
    exact ⟨_,got,rfl⟩

end ViveProofs.Parser.Layout.Static
