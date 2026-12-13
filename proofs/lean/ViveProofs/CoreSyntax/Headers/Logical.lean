-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import ViveProofs.CoreSyntax.Header.Clauses

/-! A logical header uses the lexical defaults, qualifier and
    signatures in force at its source row. A failed private header
    can request caller evidence for its missing parameter types. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source.Headers (Context Scope Entry Overlays privateDefaults)
open Vive.Source.Rows (Row)
open Vive.Surface (lexFrame)
open Vive.Surface.Frame (Callable Callables)
open Vive.Surface.Frame.Logical (header)
open Header (bind_iff)

abbrev LogicalHeader := Vive.Surface.Frame.Logical.Header

def isPrivate (r : Row) := Vive.Source.Bodies.privateHead r.slice

def Authored (ctx : Context) (s : Scope) (r : Row) (overlay : Overlays) (h : LogicalHeader) :=
  (do
    let tokens ← ctx.tokens r
    Vive.Source.Headers.checkLineHeader ctx.path tokens
    let assembly := Vive.Source.Headers.assemblyPrefix tokens
    let inputs := if assembly then tokens.eraseIdx! 1 else tokens
    let raw ← Vive.Surface.Frame.Logical.parseTokens ctx.path ctx.file inputs s.signatures
      (privateDefaults s.defaults overlay r.number) s.qualifier
    if assembly then Vive.Source.Headers.assemblyHeader inputs raw else pure raw) = .ok h

def Read (ctx : Context) (s : Scope) (r : Row) (overlay : Overlays) (h : LogicalHeader) :=
  Authored ctx s r overlay h ∧ (s.privateTypes = overlay ∨
    (∃ e, ctx.header s r s.privateTypes = .error e) ∧ s.privateTypes.isEmpty ∧ isPrivate r ∧
    Vive.Source.PrivateTypes.infer ctx.path r.slice.str s.defaults.groups = .ok overlay)

theorem resolve_iff (ctx : Context) (s : Scope) (r : Row) : ctx.resolve s r = .ok (ov,h) ↔ Read ctx s r ov h := by
  unfold Context.resolve Read
  change _ ↔ ctx.header s r ov = .ok h ∧ _
  cases first : ctx.header s r s.privateTypes with
  | ok h0 =>
    simp [pure,Except.pure]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨first,rfl⟩
    · rintro ⟨seen,rfl⟩; exact ⟨rfl,Except.ok.inj (first.symm.trans seen)⟩
  | error e =>
    have other (good : ctx.header s r ov = .ok h) : s.privateTypes ≠ ov := by
      rintro rfl; rw [first] at good; cases good
    cases s.privateTypes.isEmpty <;> cases priv : isPrivate r <;>
      simp [isPrivate] at priv <;> simp [priv,isPrivate,bind_iff,pure,Except.pure]
    all_goals try exact fun a => other a
    exact ⟨fun ⟨i,a⟩ => ⟨a,.inr i⟩,fun ⟨a,i⟩ => ⟨i.resolve_left (other a),a⟩⟩

def renamed (ctx : Context) (s : Scope) (h : LogicalHeader) : LogicalHeader :=
  {h with
    declaration := s.bindProvider (ctx.types.declaration h.declaration h.resolved)
    codeNames := s.codeNames, arithmetic := s.arithmetic, qualifier := s.qualifier}

def declare (ctx : Context) (r : Row) (scope : Scope) (name : String) (c : Callable) (peer : Option String) : Callables :=
  let calls := scope.calls.declare name c ctx.exportedOnly peer
  if Vive.Source.RowHead.begins r.slice ["extern"] then calls.hide name (ctx.line r) else calls

def Logical (ctx : Context) (r : Row) (s t : Scope) (entry : Entry) : Prop :=
  match ctx.hiddenName? r with
  | .error _ => False
  | .ok (some name) => t = {s with calls := s.calls.hide (s.qualifier ++ name) (ctx.line r)} ∧ entry = .skip
  | .ok none =>
    ∃ ov raw name c, Read ctx s r ov raw ∧
      let h := renamed ctx s raw
      Callable.ofProcedure h.declaration.header h.declaration.procedure.get! = .ok (name,c) ∧
      t = {s with privateTypes := ov, calls := declare ctx r s name c h.declaration.peer?} ∧
      entry = if ctx.exportedOnly then .skip else .logical h

theorem logical_iff (ctx : Context) (r : Row) (s : Scope) : ctx.logical s r = .ok (t,e) ↔ Logical ctx r s t e := by
  unfold Context.logical Logical
  cases ctx.hiddenName? r with
  | error msg => simp [bind,Except.bind]
  | ok hidden =>
    cases hidden with
    | some n => simp [bind,Except.bind,pure,Except.pure,eq_comm]
    | none =>
      simp only [show ∀ (k : Option String → Except String (Scope × Entry)), (Except.ok none >>= k) = k none from fun _ => rfl]
      simp only [pure_bind,bind_iff,Prod.exists,resolve_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      unfold renamed declare
      simp only [eq_comm,exists_and_left,true_and,exists_const]

theorem Logical.no_group (h : Logical ctx r s t (.group stop ds)) : False := by
  unfold Logical at h
  split at h
  · cases h
  · cases h.2
  · obtain ⟨_,_,_,_,_,_,_,eq⟩ := h
    cases e : ctx.exportedOnly <;> simp [e] at eq

theorem Logical.origin (h : Logical ctx r s t (.logical head)) :
    ctx.exportedOnly = false ∧ ∃ ov raw, Read ctx s r ov raw ∧ renamed ctx s raw = head := by
  unfold Logical at h
  split at h
  · cases h
  · cases h.2
  · obtain ⟨ov,raw,_,_,read,_,_,eq⟩ := h
    cases yes : ctx.exportedOnly <;> simp [yes] at eq
    exact ⟨rfl,ov,raw,read,eq.symm⟩

end ViveProofs.CoreSyntax.Headers
