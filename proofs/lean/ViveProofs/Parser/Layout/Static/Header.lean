-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Layout.Static.Binding

/-! The first token after a static directive follows its optional
    negation and Boolean literal, two compared words, or its family selection. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Surface.Frame.Logical.Static (Directive read)

def Negated (ts : Array Token) (i : Nat) := ts[i+2]!.text == "!"
def FlagIndex (ts : Array Token) (i : Nat) := i + if Negated ts i then 3 else 2

def Compared (ts : Array Token) (i : Nat) (v : Bool) :=
  ∃ a rel b : Token, ts[i+2]? = some a ∧ ts[i+3]? = some rel ∧ ts[i+4]? = some b ∧
    ts[i]!.line = a.line ∧ a.line = rel.line ∧ a.line = b.line ∧
    ∃ x c y, Grammar.Lexical.Integer a.text x ∧ comparison? rel.text = some c ∧
      Grammar.Lexical.Integer b.text y ∧ x < UInt64.size ∧ y < UInt64.size ∧ (c.relation v).holds x y

private theorem comparison_iff (c : Comparison) (x y : UInt64) (v : Bool) :
    ((if c.swapped then c.op.eval y x else c.op.eval x y) != c.reversed) = v ↔
      (c.relation v).holds x.toNat y.toNat := by
  open Vive.Core.IR in
  obtain ⟨op,a,b⟩ := c
  cases op <;> cases a <;> cases b <;> cases v <;>
    simp [Comparison.relation,Cmp.eval,Cmp.edge,WordRelation.flip,WordRelation.holds,
      UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,←UInt64.toNat_inj] <;> omega

private theorem compared_iff : Frame.Logical.Static.compareWords? path ts i = some v ↔ Compared ts i v := by
  have bounded (r : Vive.Core.IR.WordRelation) (x y n : Nat) :
      x < n ∧ y < n ∧ r.holds (x%n) (y%n) ↔
      x < n ∧ y < n ∧ r.holds x y := by
    refine and_congr_right (fun left => and_congr_right fun right => ?_)
    rw [Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right]
  have parsed (t : Token) (c d : Cursor) (x : Nat) :
      (Pass.finish (number t) c).toOption = some (x,d) ↔ Grammar.Lexical.Integer t.text x ∧ c = d := by
    rw [←Grammar.Lexical.number_iff]
    cases Pass.finish (number t) c <;> simp [Except.toOption]
  simp [Frame.Logical.Static.compareWords?,Compared,Option.bind_eq_some,guard,Prod.exists,parsed,
    and_assoc,comparison_iff,UInt64.size,bounded]

def Header (codes : Frame.Family.Scope) (path : String) (ts : Array Token) (i : Nat) (kind : Directive) (first : Nat) :=
  if ts[i+1]!.text = "let" then
    ∃ key digits, Binding path ts i key digits first ∧ kind = .family ⟨#[key],#[#[digits]]⟩
  else if ts[i+1]!.text = "if" then
    let p := FlagIndex ts i
    if ts[p]!.text = "true" then first = p+1 ∧ kind = .condition (!Negated ts i)
    else if ts[p]!.text = "false" then first = p+1 ∧ kind = .condition (Negated ts i)
    else first = i+5 ∧ ∃ v, Compared ts i v ∧ kind = .condition v
  else ∃ selection t, Family.Header (some codes) {path,tokens:=ts,pos:=i} selection t (ts[i+1]!.text == "expand") ∧
    kind = .family selection ∧ first = t.pos

theorem header_iff : read codes path ts i = .ok (kind,first) ↔ Header codes path ts i kind first := by
  unfold Frame.Logical.Static.read Header
  by_cases bind_ : ts[i+1]!.text = "let"
  · simp only [beq_iff_eq,bind_,↓reduceIte,bind_result,Prod.exists,binding_iff,pure,Except.pure,
      Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨key,digits,_,b,rfl,rfl⟩; exact ⟨key,digits,b,rfl⟩
    · rintro ⟨key,digits,b,rfl⟩; exact ⟨key,digits,_,b,rfl,rfl⟩
  simp only [if_neg (mt beq_iff_eq.mp bind_),if_neg bind_,pure_bind]
  by_cases cond : ts[i+1]!.text = "if"
  · have yes_ : (ts[i+1]!.text == "if") = true := beq_iff_eq.mpr cond
    simp only [yes_,cond,↓reduceIte]
    unfold FlagIndex Negated
    generalize (ts[i+2]!.text == "!") = neg
    by_cases yes : ts[i + (if neg then 3 else 2)]!.text = "true"
    · simp [yes,pure,Except.pure,eq_comm,and_comm]
    by_cases no : ts[i + (if neg then 3 else 2)]!.text = "false"
    · simp [no,pure,Except.pure,eq_comm,and_comm]
    · cases value : Frame.Logical.Static.compareWords? path ts i <;>
        simp [yes,no,failAt,bind,Except.bind,←compared_iff (path := path),value,pure,Except.pure,eq_comm,and_comm]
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
  · obtain ⟨_,_,val,_⟩ := h; exact val.progress
  split at h
  · dsimp only at h
    have next : i < FlagIndex ts i + 1 := by unfold FlagIndex; omega
    split at h <;> (try split at h) <;> omega
  · obtain ⟨_,t,got,_,rfl⟩ := h
    exact Nat.lt_of_lt_of_le (show i < i+5 by omega) got.span.2

theorem Header.family (h : Header codes path ts i (.family f) first) (loop : ts[i+1]!.text ≠ "let") :
    ∃ t, Family.Header (some codes) {path,tokens:=ts,pos:=i} f t (ts[i+1]!.text == "expand") ∧ first = t.pos := by
  rw [Header,if_neg loop] at h
  split at h
  · simp at h
  · obtain ⟨s,t,got,eq,rfl⟩ := h
    cases Directive.family.inj eq
    exact ⟨_,got,rfl⟩

end ViveProofs.Parser.Layout.Static
