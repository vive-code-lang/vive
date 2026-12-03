-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Reduction

/-! Exact constraints for literals, lexical names and ordinary calls.
    The result, actuals and formals refer to the types in a single
    assignment, including calls nested inside other actuals. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal

def Generates (lang : Language) (keys : List String) (e : Expr) :=
  ∀ {old} (q : Snapshot old), Inputs lang keys q → ∀ (expect : Option Var), Allocated (width q) expect →
    ∀ defer, Reads q (probe e expect defer q) (fun σ t => wanted lang q e σ t ∧ Matches expect σ t)

theorem value_name : Value hs names (.name t) ty ↔ names t.text = some ty :=
  ⟨fun h => by cases h; assumption, .name⟩

theorem value_boolean : Value hs names (.boolean s b) ty ↔ ty = boolTy :=
  ⟨fun h => by cases h; rfl, fun h => h.symm ▸ Value.boolean⟩

theorem generates_name (key : t.text ∈ keys) : Generates lang keys (.name t) := by
  intro old q good expect slot defer
  obtain ⟨i, hit⟩ := good.names _ key
  rw [probe_name hit]
  exact (attach_reads good.bounded i (good.locals _ _ hit) slot).congr (by
    intro σ ty
    simp [wanted, value_name, named, hit])

theorem generates_number : Generates lang keys (.literal site n) := by
  intro old q good expect slot defer
  rw [probe.eq_2]
  have h := (allocate_reads good.bounded none).attach slot
  exact h.congr (by simp [FromAnchor, wanted, Value.number])

theorem generates_boolean : Generates lang keys (.boolean site b) := by
  intro old q good expect slot defer
  rw [probe.eq_3]
  have h := (allocate_reads good.bounded (some boolTy)).attach slot
  exact h.congr (by simp [FromAnchor, wanted, value_boolean])

theorem Generates.expected {q : Snapshot old} (h : Generates lang keys a) (good : Inputs lang keys q)
    (bound : i < width q) (defer : Bool) :
    let z := (probe a (some i) defer q).2
    Establishes q z (fun σ => wanted lang q a σ (σ i)) ∧ z.locals = q.locals := by
  have out := h q good (some i) (by simpa [Allocated] using bound) defer
  exact ⟨out.discard.congr (by simp [Matches]), out.locals⟩

def Arguments (lang : Language) (q : Data) (slot : β → Assignment → Ty) (xs : List Expr)
    (ys : List β) (σ : Assignment) := Each (fun a b => wanted lang q a σ (slot b σ)) xs ys

theorem Arguments.same {q z : Data} (h : z.locals = q.locals) :
    Arguments lang z slot xs ys = Arguments lang q slot xs ys := by
  unfold Arguments wanted
  rw [named_eq h]

private theorem zip_right (hit : pair ∈ List.zip xs ys) : pair.2 ∈ ys := by
  obtain ⟨i, b, rfl⟩ := List.getElem_of_mem hit
  rw [List.getElem_zip]
  exact List.getElem_mem ..

theorem Arguments.stable {slot : β → Assignment → Ty} (ins : Inputs lang keys q)
    (fields : ∀ b ∈ ys, Captures (width q) (slot b)) : Captures (width q) (Arguments lang q slot xs ys) := by
  intro σ τ agree
  unfold Arguments Each
  have eqv (p) (mem : p ∈ xs.zip ys) :
      wanted lang q p.1 τ (slot p.2 τ) ↔ wanted lang q p.1 σ (slot p.2 σ) := by
    rw [ins.wanted _ _ _ agree, fields _ (zip_right mem) _ _ agree]
  exact propext ⟨fun h p mem => (eqv p mem).mp (h p mem), fun h p mem => (eqv p mem).mpr (h p mem)⟩

/-- The proof of a single actual against a formal can be reused in any
    larger discovery state, after earlier actuals have added equations. -/
structure Plan (lang : Language) (keys : List String) (n : Nat) (action : Expr → β → Discover old Unit)
    (slot : β → Assignment → Ty) (b : β) : Prop where
  stable : Captures n (slot b)
  read : ∀ a, Generates lang keys a → ∀ (q : Snapshot old), Inputs lang keys q → n ≤ width q →
    let z := (action a b q).2
    Establishes q z (fun σ => wanted lang q a σ (slot b σ)) ∧ z.locals = q.locals

theorem Plan.grow (h : Plan lang keys n action slot b) (size : n ≤ m) : Plan lang keys m action slot b :=
  ⟨fun σ τ same => h.stable σ τ (fun i hi => same i (Nat.lt_of_lt_of_le hi size)),
    fun a gen q ins large => h.read a gen q ins (Nat.le_trans size large)⟩

theorem sequence_establishes {ys : List β} {action : Expr → β → Discover old Unit} {q : Snapshot old}
    (ins : Inputs lang keys q) (children : ∀ a ∈ xs, Generates lang keys a)
    (formals : ∀ b ∈ ys, Plan lang keys (width q) action slot b) :
    let z := (sequence (fun p => action p.1 p.2) (xs.zip ys) q).2
    Establishes q z (Arguments lang q slot xs ys) ∧ z.locals = q.locals := by
  induction xs generalizing ys q with
  | nil => exact ⟨(Establishes.trivial ins.bounded).congr (by simp [Arguments, Each]), rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨(Establishes.trivial ins.bounded).congr (by simp [Arguments, Each]), rfl⟩
    | cons y ys =>
      obtain ⟨first, same⟩ := (formals y (by simp)).read x (children x (by simp)) q ins (Nat.le_refl _)
      obtain ⟨rest, last⟩ := ih (ys := ys) (ins.after first.grows same)
        (fun a mem => children a (List.mem_cons_of_mem _ mem))
        (fun b mem => (formals b (List.mem_cons_of_mem _ mem)).grow first.grows.size)
      rw [Arguments.same same] at rest
      have captures := Arguments.stable (xs := xs) (ys := ys) ins
        (fun b mem => (formals b (List.mem_cons_of_mem _ mem)).stable)
      have both := Establishes.then first rest captures
      simp only [List.zip_cons_cons, sequence, state_bind]
      exact ⟨both.congr (by simp [Arguments, Each]), last.trans same⟩

def formal (p : Formal) (σ : Assignment) := σ p.2.1

theorem plan_proc (bound : p.2.1 < n) : Plan lang keys n (@procArg old) formal p :=
  ⟨fun _ _ same => same _ bound, fun _ gen _ ins large => gen.expected ins (Nat.lt_of_lt_of_le bound large) true⟩

theorem generates_procedure (single : Unambiguous lang name) (head : Calls.Named lang.calls name (.procedure f))
    (arity : args.size = f.params.size) (children : ∀ a ∈ args, Generates lang keys a) :
    Generates lang keys (.call name args) := by
  intro old q ins expect slots defer
  rw [probe_procedure (ins.language.symm ▸ single) (ins.language.symm ▸ head), procArgs_sequence]
  have vars := ins.headers _ _ head.2.2
  have plan (p) (mem : p ∈ f.params.toList) := plan_proc (lang := lang) (keys := keys) (old := old)
    (vars.2 p (by simpa using mem))
  obtain ⟨seen, keeps⟩ := ask_keeps ins.bounded expect
  obtain ⟨args_, same⟩ := sequence_establishes (xs := args.toList) (ys := f.params.toList)
    (ins.after seen.grows keeps) (by simpa using children)
    (fun p mem => (plan p mem).grow seen.grows.size)
  rw [Arguments.same keeps] at args_
  have both := Establishes.then seen args_ (Arguments.stable ins (fun p mem => (plan p mem).stable))
  have out := (both.read (same.trans keeps) vars.1).attach slots
  exact out.congr (by
    intro σ ty
    simp only [wanted, value_procedure head arity, true_and]
    rfl)

theorem Generates.freshRead {q : Snapshot old} (gen : Generates lang keys e) (ins : Inputs lang keys q)
    (ty : Option Ty) (defer : Bool) :
    let p := allocate ty q
    Reads q (probe e (some p.1) defer p.2) (fun σ t => wanted lang q e σ t ∧ FromAnchor ty t) := by
  have mark := allocate_reads ins.bounded ty
  have arg := gen (allocate ty q).2 (ins.after mark.grows mark.locals) (some (allocate ty q).1)
    (by simpa [Allocated] using mark.allocated) defer
  have same : wanted lang (allocate ty q).2 e = wanted lang q e := rfl
  rw [same] at arg
  have arg' := arg.congr (r := fun σ t => wanted lang q e σ t ∧ σ (allocate ty q).1 = t) (by simp [Matches])
  have both := mark.then (next := fun σ x y => wanted lang q e σ y ∧ x = y) arg' (by
    intro σ τ agree
    dsimp only
    rw [ins.wanted e _ _ agree])
  exact both.congr (by
    intro σ t
    constructor
    · rintro ⟨a, value, h, rfl⟩
      exact ⟨h, value⟩
    · exact fun ⟨h, value⟩ => ⟨t, value, h, rfl⟩)

end ViveProofs.Inference.Discovery
