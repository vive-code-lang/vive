-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Expressions

/-! A call first observes its expected type. For an unambiguous
    declared name the observed value cannot change the selected
    head. Its argument equations can then be considered separately. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

theorem Contract.of_record (h : Contract lang σ name inputs result)
    (head : Calls.Named lang.calls name (.record ty)) :
    inputs = (lang.calls.env.fields ty).toList.map Prod.snd ∧ result = ty := by
  cases h with
  | procedure found => cases named_unique found head
  | lanes found _ _ => cases named_unique found head
  | template found _ => cases named_unique found head
  | record found => cases Calls.Target.record.inj (named_unique found head); exact ⟨rfl, rfl⟩
  | conversion found _ => cases named_unique found head

theorem Contract.of_conversion (h : Contract lang σ name inputs result)
    (head : Calls.Named lang.calls name (.conversion ty)) : ∃ arg, inputs = [arg] ∧ result = ty := by
  cases h with
  | procedure found => cases named_unique found head
  | lanes found _ _ => cases named_unique found head
  | template found _ => cases named_unique found head
  | record found => cases named_unique found head
  | conversion found arg =>
    cases Calls.Target.conversion.inj (named_unique found head)
    exact ⟨arg, rfl, rfl⟩

theorem Contract.of_template (h : Contract lang σ name inputs result)
    (head : Calls.Named lang.calls name (.template plan)) :
    ∃ t, inputs = plan.parameterTypes.toList.map (·.getD t) ∧ result = plan.resultType.getD t := by
  cases h with
  | procedure found => cases named_unique found head
  | lanes found _ _ => cases named_unique found head
  | template found t =>
    cases Calls.Target.template.inj (named_unique found head)
    exact ⟨t, rfl, rfl⟩
  | record found => cases named_unique found head
  | conversion found _ => cases named_unique found head

theorem value_record (head : Calls.Named lang.calls t (.record ty))
    (arity : args.size = (lang.calls.env.fields ty).size) :
    Value (Contract lang σ) names (.call t args) u ↔
      Each (fun a (slot : String × Ty) => Value (Contract lang σ) names a slot.2)
        args.toList (lang.calls.env.fields ty).toList ∧ u = ty := by
  rw [← each_map (Value (Contract lang σ) names) args.toList _ Prod.snd]
  constructor
  · intro val
    cases val with
    | call sig _ sub =>
      obtain ⟨rfl, rfl⟩ := sig.of_record head
      exact ⟨sub, rfl⟩
  · rintro ⟨sub, rfl⟩
    exact .call (.record head) (by simp [arity]) sub

theorem value_conversion (head : Calls.Named lang.calls t (.conversion ty)) :
    Value (Contract lang σ) names (.call t #[a]) u ↔ (∃ b, Value (Contract lang σ) names a b) ∧ u = ty := by
  constructor
  · intro val
    cases val with
    | call sig _ sub =>
      obtain ⟨arg, rfl, rfl⟩ := sig.of_conversion head
      exact ⟨⟨arg, sub (a, arg) (by simp)⟩, rfl⟩
  · rintro ⟨⟨b, sub⟩, rfl⟩
    exact .call (.conversion head b) rfl (by simpa using sub)

def uses (hs : Contracts) (names : Names) (args : Array Expr) (plan : NumericTemplate) (binder : Ty) :=
  Each (fun a (slot : Option Ty) => Value hs names a (slot.getD binder)) args.toList plan.parameterTypes.toList

theorem value_template (head : Calls.Named lang.calls t (.template plan))
    (arity : args.size = plan.parameterTypes.size) :
    Value (Contract lang σ) names (.call t args) ty ↔
      ∃ binder, uses (Contract lang σ) names args plan binder ∧ ty = plan.resultType.getD binder := by
  have fields (u) := each_map (Value (Contract lang σ) names) args.toList plan.parameterTypes.toList (·.getD u)
  constructor
  · intro val
    cases val with
    | call sig _ sub =>
      obtain ⟨b, rfl, rfl⟩ := sig.of_template head
      exact ⟨b, (fields b).mp sub, rfl⟩
  · rintro ⟨b, sub, rfl⟩
    exact .call (.template head b) (by simp [arity]) ((fields b).mpr sub)

theorem Establishes.andReads (h : Establishes q z rule) (locals : z.locals = q.locals)
    (k : Reads z pair goal) (stable : Captures (width q) goal) : Reads q pair (fun σ t => rule σ ∧ goal σ t) := by
  have both := Transfer.then (after := fun σ (_ : Unit) => goal σ) h k.toTransfer (by
    intro σ τ same
    dsimp only
    rw [stable _ _ same])
  exact ⟨both.congr (by simp), k.allocated, k.locals.trans locals⟩

theorem Reads.follow (h : Reads q pair rule) (k : Establishes pair.2 z goal)
    (locals : z.locals = pair.2.locals) (stable : Captures (width q) goal) :
    Reads q (pair.1, z) (fun σ t => rule σ t ∧ goal σ) := by
  have last := k.read locals h.allocated
  have both := h.then (next := fun σ x y => goal σ ∧ x = y) last (by
    intro σ τ same
    dsimp only
    rw [stable _ _ same])
  exact both.congr (by simp)

theorem fixed_reads {q : Snapshot old} (b : bounded q) (slot : Allocated (width q) expected) (ty : Ty) :
    Reads q (fixed ty expected q) (fun σ t => t = ty ∧ Matches expected σ t) :=
  ((allocate_reads b (some ty)).attach slot).congr (by simp [FromAnchor])

theorem Establishes.finish {q z : Snapshot old} (h : Establishes q z rule) (loc : z.locals = q.locals)
    (slot : Allocated (width q) expected) (ty : Ty) :
    Reads q (fixed ty expected z) (fun σ t => (rule σ ∧ t = ty) ∧ Matches expected σ t) := by
  have last := fixed_reads h.grows.bounded (slot.grow h.grows.size) ty
  have both := h.andReads loc last (by intro σ τ same; dsimp only; rw [slot.stable _ _ same])
  exact both.congr (by simp [and_assoc])

def Handles (lang : Language) (keys : List String) (head : Calls.Target) (name : Token) (args : Array Expr) :=
  ∀ {old} (q : Snapshot old), Inputs lang keys q → ∀ (expected : Option Var), Allocated (width q) expected →
    Reads q (perform name lang.calls.env head args expected q) (fun σ t => wanted lang q (.call name args) σ t ∧ Matches expected σ t)

theorem Handles.generates (h : Handles lang keys target name args) (single : Unambiguous lang name)
    (head : Calls.Named lang.calls name target) : Generates lang keys (.call name args) := by
  intro old q ins expected slot defer
  rw [probe_selected (ins.language.symm ▸ single) (ins.language.symm ▸ head)]
  have types : q.types = lang.calls.env := congrArg (fun l : Language => l.calls.env) ins.language
  rw [types]
  obtain ⟨ask_, loc⟩ := ask_keeps ins.bounded expected
  have out := h _ (ins.after ask_.grows loc) expected (slot.grow ask_.grows.size)
  have same : wanted lang (ask expected q).2 (.call name args) = wanted lang q (.call name args) := by
    unfold wanted
    rw [named_eq loc]
  rw [same] at out
  have both := ask_.andReads loc out (by
    intro σ τ agree
    dsimp only
    rw [ins.wanted _ _ _ agree, slot.stable _ _ agree])
  exact both.congr (by simp)

end ViveProofs.Inference.Discovery
