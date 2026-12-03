-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Transfer

/-! A module has one contract per signature slot. A rescan can add
    lexical temporaries, and it can change representatives. We compare
    assignments on the original slots. The worklist theorem composes
    exact body transfers for modules admitting a common assignment. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

abbrev Requirements := Decl → Meaning

def All (decls : Array Decl) (requirements : Requirements) (σ : Assignment) :=
  ∀ d ∈ decls, requirements d σ

private def here (decls : Array Decl) (requirements : Requirements) (i : Nat) (σ : Assignment) :=
  ∀ h : i < decls.size, requirements decls[i] σ

private theorem All.here (h : All ds req σ) (i : Nat) : here ds req i σ :=
  fun b => h _ (Array.getElem_mem b)

/-- A body law must hold at any point in discovery, where the signature
    cells are allocated and may already have acquired more information. -/
structure Scans (lang : Language) (n : Nat) (decls : Array Decl) (req : Requirements) : Prop where
  stable : ∀ d ∈ decls, Captures n (req d)
  body : ∀ {old} (q : Snapshot old), language q = lang → n ≤ width q → bounded q → q.locals = {} →
    ∀ i (h : i < decls.size), Establishes q (visit decls i q).2 (req decls[i])

theorem Scans.all_stable (h : Scans lang n ds req) (extent : n ≤ m)
    (same : AgreesOn m σ τ) (all : All ds req σ) : All ds req τ := by
  intro d mem
  rw [h.stable d mem σ τ (fun i hi => same i (Nat.lt_of_lt_of_le hi extent))]
  exact all d mem

private def enter (ctx : Data) (work : PrivateInputs.Agenda) (n : Nat) (rest : List Nat)
    (next : work.todo = n :: rest) : Snapshot work :=
  ⟨{ctx with locals := {}, deferred := ctx.deferred.erase n}, ⟨{work with current := n, todo := rest, scheduled := work.scheduled.set! n false},
    .inr ⟨rfl, by simp [next]⟩⟩⟩

private theorem Scans.advance (spec : Scans lang n ds req) (ctx : Data) (same : language ctx = lang)
    (width : n ≤ width ctx) (bound : bounded ctx) (clean : ctx.deferred = {}) (todo : work.todo = i :: rest) :
    Establishes (enter ctx work i rest todo) (PrivateInputs.advance ds ctx work i rest todo) (here ds req i) := by
  let q := enter ctx work i rest todo
  let z := (visit ds i q).2
  have step : Establishes q z (here ds req i) := by
    by_cases b : i < ds.size
    · exact (spec.body q same width bound rfl i b).congr (by simp [here, b])
    · have skipped : z = q := by
        unfold z visit
        rw [getElem!_neg ds i b]
        rfl
      rw [skipped]
      exact (Establishes.trivial bound).congr (by simp [here, b])
  have old : z.deferred = ctx.deferred.erase i := step.grows.replacements
  change Establishes q (finishScan z) _
  have skip : finishScan z = z := by simp [finishScan, old, clean]
  rw [skip]
  exact step

private structure Processed (decls : Array Decl) (req : Requirements) (ctx : Data)
    (todo : List Nat) (forest : Forest) : Prop where
  bounded : Bounded forest.nodes
  size : width ctx ≤ forest.nodes.size
  sound : ∀ σ, Fits forest.nodes σ → fits ctx σ ∧ ∀ i ∈ todo, here decls req i σ
  complete : ∀ σ, fits ctx σ → All decls req σ → ∃ τ, Fits forest.nodes τ ∧ AgreesOn (width ctx) σ τ

private theorem run_empty (h : work.todo = []) : run ds ctx work = ctx.forest := by
  rw [run.eq_def]
  split <;> simp_all

private theorem run_cons (h : work.todo = i :: rest) :
    run ds ctx work = run ds (advance ds ctx work i rest h).toData (advance ds ctx work i rest h).pending.queue := by
  rw [run.eq_def]
  split
  · simp_all
  · rename_i j js found
    obtain ⟨rfl, rfl⟩ := List.cons.inj (h.symm.trans found)
    rfl

private theorem processed (spec : Scans lang n ds req) (ctx : Data) (work : PrivateInputs.Agenda)
    (same : language ctx = lang) (extent : n ≤ width ctx) (bound : bounded ctx) (clean : ctx.deferred = {})
    (possible : ∃ σ, fits ctx σ ∧ All ds req σ) : Processed ds req ctx work.todo (run ds ctx work) := by
  induction ctx, work using run.induct ds with
  | case1 ctx work empty =>
    rw [run_empty empty, empty]
    exact ⟨bound, Nat.le_refl _, fun σ sat => ⟨sat, by simp⟩,
      fun σ sat _ => ⟨σ, sat, AgreesOn.refl _ _⟩⟩
  | case2 ctx work i rest todo z ih =>
    have turn := spec.advance ctx same extent bound clean todo
    have size : width ctx ≤ width z := turn.grows.size
    have extend (σ) (sat : fits ctx σ) (all : All ds req σ) :
        ∃ τ, fits z τ ∧ All ds req τ ∧ AgreesOn (width ctx) σ τ := by
      obtain ⟨τ, model, agree, _⟩ := turn.complete σ () sat (all.here i)
      exact ⟨τ, model, spec.all_stable extent agree all, agree⟩
    obtain ⟨σ, sat, all⟩ := possible
    obtain ⟨τ, model, every, _⟩ := extend σ sat all
    have old : z.deferred = ctx.deferred.erase i := turn.grows.replacements
    have next := ih (turn.grows.language.trans same) (Nat.le_trans extent size) turn.grows.bounded
      (by simp [old, clean]) ⟨τ, model, every⟩
    rw [run_cons todo]
    change Processed ds req ctx work.todo (run ds z.toData z.pending.queue)
    rw [todo]
    refine ⟨next.bounded, Nat.le_trans size next.size, ?_, ?_⟩
    · intro ρ good
      obtain ⟨step, remaining⟩ := next.sound ρ good
      refine ⟨turn.grows.retains _ step, ?_⟩
      intro j h
      rcases List.mem_cons.mp h with rfl | more
      · exact turn.sound ⟨σ, (), sat, all.here _⟩ ρ step
      · exact remaining _ (turn.grows.todo more)
    · intro ρ good body
      obtain ⟨ξ, mid, kept, agree⟩ := extend ρ good body
      obtain ⟨η, final, agree'⟩ := next.complete ξ mid kept
      exact ⟨η, final, agree.then size agree'⟩

/-- Initial annotations and source equations occupy the original signature
    cells. No declaration gets a separate copy at any of its callers. -/
def Solution (q : Problem) (ds : Array Decl) (req : Requirements) (σ : Assignment) :=
  Model q.store σ ∧ All ds req σ

structure Exact (q : Problem) (ds : Array Decl) (req : Requirements) (forest : Forest) : Prop where
  bounded : Bounded forest.nodes
  size : q.store.size ≤ forest.nodes.size
  sound : ∀ σ, Fits forest.nodes σ → Solution q ds req σ
  complete : ∀ σ, Solution q ds req σ → ∃ τ, Fits forest.nodes τ ∧ AgreesOn q.store.size σ τ

theorem discover_exact (spec : Scans (language (context q)) q.store.size ds req)
    (bound : Bounded q.store.forest.nodes) (compatible : ∃ σ, Solution q ds req σ) :
    Exact q ds req (discover q ds) := by
  have h := processed spec (context q) (initial q.store.forest ds.size) rfl (Nat.le_refl _) bound rfl compatible
  refine ⟨h.bounded, h.size, ?_, fun σ sol => h.complete σ sol.1 sol.2⟩
  intro σ sat
  obtain ⟨base, all⟩ := h.sound _ sat
  refine ⟨base, ?_⟩
  intro d mem
  obtain ⟨i, b, rfl⟩ := Array.mem_iff_getElem.mp mem
  exact all i (List.mem_range.mpr b) b

def reported (f : Forest) (i : Var) := (Unification.cell f.nodes (f.find i).index).type

theorem Exact.principal (h : Exact q ds req f) (slot : i < q.store.size) (ty : Ty) :
    reported f i = some ty ↔ ∀ σ, Solution q ds req σ → σ i = ty := by
  have iff_ := Unification.known_iff f i ty
  rw [(f.find i).trace.types] at iff_
  rw [reported, iff_]
  constructor
  · intro forced σ sol
    obtain ⟨τ, sat, agree⟩ := h.complete σ sol
    exact (agree _ slot).symm.trans (forced τ sat)
  · intro forced σ sat
    exact forced σ (h.sound σ sat)

theorem Exact.free (h : Exact q ds req f) (unknown : reported f i = none) (ty : Ty) :
    ∃ σ, Solution q ds req σ ∧ σ i = ty :=
  ⟨f.resolve (fun _ => ty), h.sound _ (resolve_fits ..), by
    simp [reported] at unknown
    simp [Forest.resolve, unknown]⟩

/-- Changing the work order, even repeating a declaration, gives the
    same answers on the original signature cells. -/
theorem Exact.order_independent (h : Exact q ds req f) (k : Exact q es req g)
    (members : ∀ d, d ∈ ds ↔ d ∈ es) (slot : i < q.store.size) : reported f i = reported g i := by
  have same (σ) : Solution q ds req σ ↔ Solution q es req σ := by simp only [Solution, All, members]
  have both (ty) : reported f i = some ty ↔ reported g i = some ty := by
    simp only [h.principal slot, k.principal slot, same]
  cases left : reported f i with
  | some ty => exact ((both ty).mp left).symm
  | none =>
    cases right : reported g i with
    | none => rfl
    | some ty => cases left.symm.trans ((both ty).mpr right)

end ViveProofs.Inference.Discovery
