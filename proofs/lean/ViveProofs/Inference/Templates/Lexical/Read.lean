-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Lexical.References
import ViveProofs.Inference.Templates.Packed

/-! The production reader accepts exactly the statement and
    expression forms of the dependency grammar. Its output follows
    their ordered mentions, with domain and packed primitives removed. -/

namespace ViveProofs.Inference.Templates.Lexical

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (readExpr readStmt)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

local macro "unchanged" : tactic => `(tactic| (
  constructor
  · intro eq; cases eq; constructor
  · intro h; cases h; rfl))

local macro "child" : tactic => `(tactic| (
  constructor
  · intro h; constructor; exact h
  · intro h; cases h; assumption))

local macro "sequence_two" : tactic => `(tactic| (
  constructor
  · rintro ⟨t, h, k⟩
    constructor <;> assumption
  · intro h
    cases h
    apply Exists.intro
    constructor <;> assumption))

theorem term_iff (path binder : String) (r z : Tokens) (e : Expr) :
    readExpr path binder r e = .ok z ↔ Term binder r e z := by
  induction r,e using Elaboration.Templates.readExpr.induct binder generalizing z with
  | case1 | case2 | case3 => rw [readExpr,pure_ok]; unchanged
  | case4 _ _ _ ih => rw [readExpr,ih]; child
  | case5 _ _ _ _ left right =>
    rw [readExpr, bind_ok]
    simp only [left, right]
    sequence_two
  | case6 r t xs args =>
    rw [readExpr, (terms binder).array args]
    simp only [beq_iff_eq]
    child
  | case7 _ _ _ _ first arms =>
    have out := (terms binder).fold (map := value) arms
    rw [readExpr,bind_ok]
    simp only [first, out]
    sequence_two
  | case8 =>
    rw [readExpr,bound_read]
    exact ⟨fun ⟨head,eq⟩ => eq ▸ .bound head, fun h => by cases h; exact ⟨by assumption,rfl⟩⟩
  | case9 =>
    constructor
    · intro h
      rw [Elaboration.Templates.readExpr.eq_9] at h <;> first | assumption | cases h
    · intro h; cases h <;> simp_all

theorem step_iff (path binder : String) (r z : Tokens) (st : Stmt) :
    readStmt path binder r st = .ok z ↔ Step binder r st z := by
  induction r,st using Elaboration.Templates.readStmt.induct generalizing z with
  | case1 | case2 | case3 => rw [readStmt,term_iff]; child
  | case4 _ _ _ _ pos neg =>
    rw [readStmt,bind_ok]
    simp only [bind_ok, term_iff, (body binder).array pos, (body binder).array neg]
    constructor
    · rintro ⟨_,x,_,y,n⟩
      exact .branch x y n
    · intro h
      cases h with
      | branch x y n => exact ⟨_,x,_,y,n⟩
  | case5 _ _ _ ih | case6 _ _ _ _ ih =>
    rw [readStmt,bind_ok]
    simp only [term_iff, (body binder).array ih]
    sequence_two
  | case7 => rw [readStmt,pure_ok]; unchanged
  | case8 =>
    constructor
    · intro h
      rw [Elaboration.Templates.readStmt.eq_8] at h <;> first | assumption | cases h
    · intro h; cases h <;> simp_all

theorem body_iff (path binder : String) (xs : Array Stmt) (r z : Tokens) :
    xs.foldlM (readStmt path binder) r = .ok z ↔ Body binder r xs.toList z :=
  (body binder).array (fun s x _ t => step_iff path binder s t x) r z

def dependencies (env : TypeEnv) (declared : String → Bool) (tokens : Tokens) :=
  tokens.filterMap fun t =>
    if !env.converts t && (Elaboration.Templates.lane? env declared t).isNone then some t.text else none

def References (env : TypeEnv) (declared : String → Bool) (t : NumericTemplate) (calls : Array String) :=
  ∃ fn stmts tokens, t.decl.value = .function fn ∧ fn.body = .statements stmts ∧
    Body t.binder.text #[] stmts.toList tokens ∧ dependencies env declared tokens = calls

theorem calls_iff (env : TypeEnv) (declared : String → Bool) (t : NumericTemplate) (calls : Array String) :
    Elaboration.Templates.calls env t declared = .ok calls ↔ References env declared t calls := by
  unfold Elaboration.Templates.calls References
  cases t.decl.value <;> try {simp [failAt]}
  rename_i fn
  cases fn with
  | mk types params result effects exits block span =>
    cases block <;> try {simp [failAt]}
    simp only [bind_ok, pure_ok, body_iff]
    simp [dependencies]

end ViveProofs.Inference.Templates.Lexical
