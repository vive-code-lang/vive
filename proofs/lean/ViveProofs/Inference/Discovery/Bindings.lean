-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Expressions

/-! Local aliases carry the same constraints as their initializers.
    A type annotation adds its exact nominal type. A later binding
    shadows the earlier lexical name in the current block. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

structure Yields (lang : Language) (keys : List String) (q z : Snapshot old) (rule : Relation Names) : Prop
    extends Transfer q z (named z) rule where
  inputs : Inputs lang keys z

theorem Yields.congr (h : Yields lang keys q z rule) (same : ∀ σ Γ, rule σ Γ ↔ next σ Γ) :
    Yields lang keys q z next := ⟨h.toTransfer.congr same, h.inputs⟩

theorem Yields.then {next : Assignment → Names → Names → Prop} (h : Yields lang ys q z first)
    (k : Yields lang zs z r (fun σ => next σ (named z σ))) (stable : Captures (width q) next) :
    Yields lang zs q r (fun σ Γ => ∃ mid, first σ mid ∧ next σ mid Γ) :=
  ⟨h.toTransfer.then k.toTransfer stable, k.inputs⟩

theorem Yields.discard (h : Yields lang keys q z rule) : Establishes q z (fun σ => ∃ Γ, rule σ Γ) :=
  (h.toTransfer.map (fun _ => ())).congr (by simp)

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

def initialized (e : Expr) (ann : Option Token) (q : Snapshot old) :=
  let mark := annotate ann q
  probe e mark.1 false mark.2

def annotation (lang : Language) (ann : Option Token) := ann.map (fun t => lang.calls.env.annotation t.text)

theorem Generates.initializer {q : Snapshot old} (gen : Generates lang keys e) (ins : Inputs lang keys q)
    (note : Option Token) : Reads q (initialized e note q)
      (fun σ t => wanted lang q e σ t ∧ FromAnchor (annotation lang note) t) := by
  cases note with
  | none =>
    exact (gen q ins none (by simp [Allocated]) false).congr (by simp [Matches, FromAnchor, annotation])
  | some t =>
    have types : lang.calls.env = q.types := (congrArg (fun l : Language => l.calls.env) ins.language).symm
    simp only [annotation, Option.map_some, types]
    exact gen.freshRead ins (some (q.types.annotation t.text)) false

def introduce (q : Snapshot old) (name : Token) (v : Var) := (setLocal name v q).2

theorem introduce_named (q : Snapshot old) (name : Token) (i : Var) (σ : Assignment) :
    named (introduce q name i) σ = bindName (named q σ) name.text (σ i) := by
  funext k
  change ((q.locals.insert name.text i)[k]?).map σ = _
  by_cases e : name.text = k <;> simp [Std.HashMap.getElem?_insert, e, bindName, named]

theorem introduce_inputs {q : Snapshot old} (ins : Inputs lang keys q) (t : Token) (slot : i < width q) :
    Inputs lang (t.text :: keys) (introduce q t i) := by
  refine ⟨ins.language, ins.bounded, ins.headers, ?_, ?_⟩
  · intro k v eq
    change (q.locals.insert t.text i)[k]? = some v at eq
    change v < width q
    by_cases e : t.text = k
    · have hit : i = v := by simpa [e] using eq
      exact hit ▸ slot
    · exact ins.locals _ _ (by simpa [Std.HashMap.getElem?_insert, e] using eq)
  · intro k mem
    change ∃ j, (q.locals.insert t.text i)[k]? = some j
    by_cases e : t.text = k
    · exact ⟨i, by simp [e]⟩
    · obtain ⟨v, eq⟩ := ins.names k ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
      exact ⟨v, by simp [Std.HashMap.getElem?_insert, e, eq]⟩

theorem Reads.introduce {q : Snapshot old} (h : Reads q p rule) (ins : Inputs lang keys q) (t : Token) :
    Yields lang (t.text :: keys) q (Discovery.introduce p.2 t p.1)
      (fun σ Γ => ∃ ty, rule σ ty ∧ Γ = bindName (named q σ) t.text ty) := by
  let z := Discovery.introduce p.2 t p.1
  have g := h.grows
  have step : Growth q z := ⟨g.language, g.size, g.bounded, g.todo, g.retains⟩
  have after (σ) : named z σ = bindName (named q σ) t.text (σ p.1) := by
    rw [introduce_named, named_eq h.locals]
  refine ⟨⟨step, ?_, ?_⟩, introduce_inputs (ins.after g h.locals) t h.allocated⟩
  · rintro σ Γ sat ⟨ty, s, rfl⟩
    obtain ⟨τ, model, agree, val⟩ := h.complete σ ty sat s
    exact ⟨τ, model, agree, by rw [after, val, ins.locals.stable _ _ agree]⟩
  rintro ⟨σ, Γ, sat, ty, valid, _⟩ τ model
  exact ⟨_, h.sound ⟨σ, ty, sat, valid⟩ τ model, after τ⟩

theorem Establishes.keeps {q z : Snapshot old} (h : Establishes q z rule)
    (ins : Inputs lang keys q) (same : z.locals = q.locals) :
    Yields lang keys q z (fun σ Γ => rule σ ∧ named q σ = Γ) := by
  refine ⟨⟨h.grows, ?_, ?_⟩, ins.after h.grows same⟩
  · rintro σ Γ sat ⟨s, rfl⟩
    obtain ⟨τ, model, agree, _⟩ := h.complete σ () sat s
    exact ⟨τ, model, agree, by rw [named_eq same, ins.locals.stable _ _ agree]⟩
  rintro ⟨σ, Γ, sat, valid, _⟩ τ model
  exact ⟨h.sound ⟨σ, (), sat, valid⟩ τ model, congrFun (named_eq same).symm τ⟩

theorem Establishes.restore {q z : Snapshot old} (h : Establishes q z rule) (locals : Std.HashMap String Var) :
    Establishes q {z with locals} rule :=
  ⟨⟨h.grows.language, h.grows.size, h.grows.bounded, h.grows.todo, h.grows.retains⟩, h.complete, h.sound⟩

end ViveProofs.Inference.Discovery
