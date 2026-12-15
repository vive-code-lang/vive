-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import ViveProofs.CoreSyntax.Header.Clauses

/-! A logical header uses the lexical defaults, qualifier and
    signatures in force at its source row. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source.Headers (Context Scope Entry)
open Vive.Source.Rows (Row)
open Vive.Surface.Frame (Callable Callables)
open Header (bind_iff)

abbrev LogicalHeader := Vive.Surface.Frame.Logical.Header

def Read (ctx : Context) (s : Scope) (r : Row) (h : LogicalHeader) :=
  ∃ ts, ctx.tokens r = .ok ts ∧ Vive.Source.Headers.checkLineHeader ctx.path ts = .ok () ∧
    let assembly := Vive.Source.Headers.assemblyPrefix ts
    let core := Vive.Source.Headers.coreBody? ts
    let inputs := if assembly then #[ts[0]!.toSite.token "fn"] ++ ts.extract 2 ts.size else core.elim ts (·.header ts)
    ∃ raw, Vive.Surface.Frame.Logical.parseTokens ctx.path ctx.file inputs s.signatures s.defaults s.qualifier #[] ctx.typeName? = .ok raw ∧
      let trailing := ts.back!.line - r.number
      let bodyRange? := if ctx.exportedOnly || assembly || core.isSome || !raw.expression.isEmpty then none else
        some (Vive.Source.Rows.BodyRange.capture (r.through trailing))
      let continued := {raw with trailing,bodyRange?}
      (if assembly then Vive.Source.Headers.assemblyHeader inputs continued else core.elim (pure continued) (·.bind continued)) = .ok h

theorem header_iff : (ctx : Context).header s r = .ok h ↔ Read ctx s r h := by
  simp [Context.header,Context.tokenHeader,Read,bind_iff,show ∀ u : Unit, u = () from fun _ => rfl]

def renamed (ctx : Context) (s : Scope) (h : LogicalHeader) : LogicalHeader :=
  {h with
    declaration := ctx.types.declaration h.declaration h.resolved
    arithmetic := s.arithmetic, qualifier := s.qualifier}

def Logical (ctx : Context) (r : Row) (s t : Scope) (entry : Entry) : Prop :=
  match ctx.hiddenName? r with
  | .error _ => False
  | .ok (some (name,trailing)) => t = {s with calls := s.calls.hide (s.qualifier ++ name) (ctx.line r)} ∧ entry = .hidden trailing
  | .ok none =>
    ∃ raw name c, Read ctx s r raw ∧
      let h := renamed ctx s raw
      Callable.ofProcedure h.declaration.publicLabels.header h.declaration.publicLabels.procedure.get! = .ok (name,c) ∧
      t = {s with
        physicalBody := h.instructions
        calls := s.calls.declare name
          {c with frame := c.frame.bindFrames ctx.types.bindings,binders := h.binders,qualifier := s.qualifier}
          ctx.exportedOnly h.declaration.peer?} ∧
      entry = if ctx.exportedOnly then .hidden h.trailing else .logical h

theorem logical_iff (ctx : Context) (r : Row) (s : Scope) : ctx.logical s r = .ok (t,e) ↔ Logical ctx r s t e := by
  unfold Context.logical Context.worker Logical
  cases ctx.hiddenName? r with
  | error msg => simp [bind,Except.bind]
  | ok hidden =>
    cases hidden with
    | some n => cases n; simp [bind,Except.bind,pure,Except.pure,eq_comm]
    | none =>
      simp only [show ∀ (k : Option (String × Nat) → Except String (Scope × Entry)), (Except.ok none >>= k) = k none from fun _ => rfl]
      simp only [pure_bind,bind_iff,Prod.exists,header_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      unfold renamed
      simp only [eq_comm,exists_and_left,true_and,exists_const]
      rfl

theorem Logical.no_group (h : Logical ctx r s t (.group stop ds)) : False := by
  unfold Logical at h
  split at h
  · cases h
  · cases h.2
  · obtain ⟨_,_,_,_,_,_,eq⟩ := h
    cases e : ctx.exportedOnly <;> simp [e] at eq

theorem Logical.origin (h : Logical ctx r s t (.logical head)) :
    ctx.exportedOnly = false ∧ ∃ raw, Read ctx s r raw ∧ renamed ctx s raw = head := by
  unfold Logical at h
  split at h
  · cases h
  · cases h.2
  · obtain ⟨raw,_,_,read,_,_,eq⟩ := h
    cases yes : ctx.exportedOnly <;> simp [yes] at eq
    exact ⟨rfl,raw,read,eq.symm⟩

end ViveProofs.CoreSyntax.Headers
