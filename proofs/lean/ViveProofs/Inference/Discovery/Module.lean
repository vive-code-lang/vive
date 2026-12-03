-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Agenda
import ViveProofs.Inference.Discovery.Nested

/-! The source equations of the prepared statement bodies determine the
    private signatures. Every call and definition uses the same ground
    assignment, including recursive components and unused bodies.
    Discovery order can change the representatives and temporary cells. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal

def paramKeys (f : Signature) := f.params.toList.foldl (fun ks p => p.1.text :: ks) []
def formals (f : Signature) (σ : Assignment) : Names :=
  f.params.toList.foldl (fun ns p => bindName ns p.1.text (σ p.2.1)) (fun _ => none)

theorem HeaderSlots.formals (h : HeaderSlots n f) : Captures n (Discovery.formals f) := by
  intro σ τ same
  have all (slots : List Formal) (Γ : Names) (bound : ∀ p ∈ slots, p.2.1 < n) :
      slots.foldl (fun ns p => bindName ns p.1.text (τ p.2.1)) Γ =
        slots.foldl (fun ns p => bindName ns p.1.text (σ p.2.1)) Γ := by
    induction slots generalizing Γ with
    | nil => rfl
    | cons a rest ih =>
      rw [List.foldl_cons, List.foldl_cons, same _ (bound a (by simp))]
      exact ih _ fun p mem => bound p (List.mem_cons_of_mem _ mem)
  exact all _ _ fun p mem => h.2 p (by simpa using mem)

private def loadFormal (p : Formal) : Discover old Unit := setLocal p.1 p.2.1

private theorem loadFormals (f : Signature) :
    parameters (old := old) f = sequence loadFormal f.params.toList := by
  rw [← forIn_sequence]
  unfold parameters
  rfl

private theorem loaded {q : Snapshot old} (ins : Inputs lang keys q) (ps : List Formal)
    (bound : ∀ p ∈ ps, p.2.1 < width q) :
    let z := (sequence loadFormal ps q).2
    Inputs lang (ps.foldl (fun ks p => p.1.text :: ks) keys) z ∧
    (∀ σ, named z σ = ps.foldl (fun ns p => bindName ns p.1.text (σ p.2.1)) (named q σ)) ∧
    z.forest = q.forest ∧ z.pending = q.pending ∧ z.deferred = q.deferred := by
  induction ps generalizing q keys with
  | nil => exact ⟨ins, fun _ => rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    have enter := introduce_inputs ins p.1 (bound p (by simp))
    obtain ⟨s, names, forest, work⟩ := ih enter (fun x mem => bound x (List.mem_cons_of_mem _ mem))
    refine ⟨s, fun σ => ?_, forest, work⟩
    rw [List.foldl_cons, ← introduce_named]
    exact names σ

private theorem started {q : Snapshot old} (ins : Inputs lang [] q) (blank : q.locals = {})
    (slots : HeaderSlots (width q) f) :
    let z := (parameters f q).2
    Inputs lang (paramKeys f) z ∧ named z = formals f ∧ z.forest = q.forest ∧ z.pending = q.pending ∧ z.deferred = q.deferred := by
  rw [loadFormals]
  obtain ⟨inputs, vals, forest, work⟩ := loaded ins f.params.toList fun p mem => slots.2 p (by simpa using mem)
  refine ⟨inputs, ?_, forest, work⟩
  funext σ
  have empty : named q σ = fun _ => none := by funext k; simp [named, blank]
  exact (vals σ).trans (by rw [empty]; rfl)

/-- The syntactic item with a body and a prepared monomorphic signature.
    Templates and imports without such a body have their own contracts. -/
def participant (lang : Language) (d : Decl) : Option (Array Stmt × Signature) := do
  let .function fn := d.value | none
  let .statements body := fn.body | none
  let f ← lang.calls.signatures[d.name.text]?
  return (body, f)

private theorem participant_header (hit : participant lang d = some (body, f)) :
    lang.calls.signatures[d.name.text]? = some f := by
  unfold participant at hit
  split at hit <;> try cases hit
  split at hit <;> try cases hit
  cases h : lang.calls.signatures[d.name.text]? <;> simp_all

def requirement (lang : Language) (d : Decl) (σ : Assignment) :=
  ∀ body f, participant lang d = some (body, f) →
    ∃ names, Block lang (Contract lang σ) (σ f.result) (formals f σ) body.toList names

structure Module (lang : Language) (n : Nat) (decls : Array Decl) : Prop where
  headers : Headers n lang
  script : ∀ d ∈ decls, ∀ body f, participant lang d = some (body, f) →
    ∃ last, Script lang (paramKeys f) body.toList last

private theorem Headers.requirement (h : Headers n lang) (d : Decl) :
    Captures n (Discovery.requirement lang d) := by
  intro σ τ same
  unfold Discovery.requirement
  have agree (body f) (has : participant lang d = some (body, f)) :
      (∃ names, Block lang (Contract lang τ) (τ f.result) (formals f τ) body.toList names) ↔
        ∃ names, Block lang (Contract lang σ) (σ f.result) (formals f σ) body.toList names := by
    have slots := h _ _ (participant_header has)
    rw [h.contracts σ τ same, same _ slots.1, slots.formals σ τ same]
  exact propext ⟨fun valid b f hit => (agree b f hit).mp (valid b f hit),
    fun valid b f hit => (agree b f hit).mpr (valid b f hit)⟩

private theorem visit_cases (ds : Array Decl) (n : Nat) (q : Snapshot old) :
    (visit ds n q).2 = match participant (language q) ds[n]! with
      | none => q
      | some (body, sig) => (scan body sig.result (parameters sig q).2).2 := by
  unfold visit participant
  cases ds[n]!.value <;> try rfl
  rename_i fn
  dsimp only
  cases fn.body <;> try rfl
  simp only [state_bind, state_get, language]
  cases q.signatures[ds[n]!.name.text]? <;> rfl

private theorem entry_action {q : Snapshot old} (ins : Inputs lang [] q) (blank : q.locals = {})
    (slots : HeaderSlots (width q) f) (script : Script lang (paramKeys f) body.toList last) :
    Establishes q (scan body f.result (parameters f q).2).2
      (fun σ => ∃ names, Block lang (Contract lang σ) (σ f.result) (formals f σ) body.toList names) := by
  let z := (parameters f q).2
  obtain ⟨params, names, forest, pending, edges⟩ := started ins blank slots
  have width : width z = width q := congrArg (fun f : Forest => f.nodes.size) forest
  have one : Establishes q z (fun _ => True) := by
    have model (σ) : fits z σ = fits q σ := congrArg (fun f : Forest => Fits f.nodes σ) forest
    have g : Growth q z := ⟨params.language.trans ins.language.symm, Nat.le_of_eq width.symm, params.bounded, edges,
      Watching.Tracking.still pending forest, fun σ m => model σ ▸ m⟩
    exact ⟨g, fun σ _ m _ => ⟨σ, (model σ).symm ▸ m, AgreesOn.refl _ _, rfl⟩,
      fun _ _ _ => True.intro⟩
  have sub := (RunsList.block (script_generates script f.result) z params (width.symm ▸ slots.1)).discard
  rw [names] at sub
  have all := Establishes.then one sub (by
    intro σ τ agree
    dsimp only
    rw [ins.block_stable slots.1 _ _ _ agree, slots.formals _ _ agree])
  exact all.congr (by simp [ListRule])

theorem Module.scans (h : Module lang n ds) : Scans lang n ds (requirement lang) := by
  refine ⟨fun d _ => h.headers.requirement d, ?_⟩
  intro old q same large bound blank i valid
  have ins : Inputs lang [] q := ⟨same, bound, h.headers.grow large, by simp [Locals, blank], by simp⟩
  rw [visit_cases, same, getElem!_pos ds i valid]
  cases hit : participant lang ds[i] with
  | none => exact (Establishes.trivial bound).congr (by simp [requirement, hit])
  | some pair =>
    obtain ⟨body, f⟩ := pair
    obtain ⟨last, script⟩ := h.script _ (Array.getElem_mem valid) _ _ hit
    have slots := ins.headers _ _ (participant_header hit)
    exact (entry_action ins blank slots script).congr (by simp [requirement, hit])

def Profile (q : Problem) (ds : Array Decl) := Module (language (context q)) q.store.size ds
def Satisfies (q : Problem) (ds : Array Decl) := Solution q ds (requirement (language (context q)))

/-- The original slots of the final discovery forest represent exactly
    the initial annotations and the ground lexical equations of every
    participating source body. -/
theorem module_exact (shape : Profile q ds) (bound : Bounded q.store.forest.nodes)
    (compatible : ∃ σ, Satisfies q ds σ) : Exact q ds (requirement (language (context q))) (discover q ds) :=
  discover_exact (Module.scans shape) bound compatible

theorem inferred_iff (shape : Profile q ds) (bound : Bounded q.store.forest.nodes)
    (compatible : ∃ σ, Satisfies q ds σ) (slot : i < q.store.size) (ty : Ty) :
    reported (discover q ds) i = some ty ↔ ∀ σ, Satisfies q ds σ → σ i = ty :=
  (module_exact shape bound compatible).principal slot ty

theorem order_independent (shape : Profile q ds) (bound : Bounded q.store.forest.nodes)
    (compatible : ∃ σ, Satisfies q ds σ) (members : ∀ d, d ∈ ds ↔ d ∈ es) (slot : i < q.store.size) :
    reported (discover q ds) i = reported (discover q es) i := by
  have profile : Profile q es := ⟨shape.headers, fun d mem => shape.script d ((members d).mpr mem)⟩
  have model : ∃ σ, Satisfies q es σ := by simpa only [Satisfies, Solution, All, members] using compatible
  exact (module_exact shape bound compatible).order_independent (module_exact profile bound model) members slot

end ViveProofs.Inference.Discovery
