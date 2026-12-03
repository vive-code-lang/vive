-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Transfer

/-! Allocation, observation and equality in the private-input pass.
    Attaching an expected slot equates its type with the expression
    while preserving the lexical scope and pending declarations. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

def Allocated (size : Nat) (expect : Option Var) := ∀ i, expect = some i → i < size
def Matches (expect : Option Var) (σ : Assignment) (ty : Ty) := ∀ i, expect = some i → σ i = ty

theorem Allocated.grow (h : Allocated n e) (size : n ≤ m) : Allocated m e :=
  fun i ok => Nat.lt_of_lt_of_le (h i ok) size

theorem Allocated.stable (h : Allocated n e) : Captures n (Matches e) := by
  intro σ τ same
  funext t
  cases e with
  | none => simp [Matches]
  | some i => simp [Matches, same i (h i rfl)]

structure Reads (q : Snapshot old) (pair : Var × Snapshot old) (rule : Relation Ty) : Prop
    extends Transfer q pair.2 (fun σ => σ pair.1) rule where
  allocated : pair.1 < width pair.2
  locals : pair.2.locals = q.locals

theorem Reads.congr (h : Reads q pair p) (same : ∀ σ t, p σ t ↔ r σ t) : Reads q pair r :=
  ⟨h.toTransfer.congr same, h.allocated, h.locals⟩

theorem Reads.pure {q : Snapshot old} (b : bounded q) (i : Var) (hi : i < width q) :
    Reads q (i, q) (fun σ t => σ i = t) :=
  ⟨.pure b _, hi, rfl⟩

theorem Reads.then {next : Assignment → Ty → Ty → Prop}
    (h : Reads q pair p) (k : Reads pair.2 out (fun σ => next σ (σ pair.1)))
    (stable : Captures (width q) next) : Reads q out (fun σ b => ∃ a, p σ a ∧ next σ a b) :=
  ⟨h.toTransfer.then k.toTransfer stable, k.allocated, k.locals.trans h.locals⟩

theorem Reads.discard (h : Reads q pair p) : Establishes q pair.2 (fun σ => ∃ t, p σ t) :=
  (h.toTransfer.map (fun _ => ())).congr (by simp)

theorem Establishes.read {q z : Snapshot old} (h : Establishes q z p) (loc : z.locals = q.locals)
    (slot : i < width q) : Reads q (i, z) (fun σ t => p σ ∧ σ i = t) := by
  refine ⟨⟨h.grows, ?_, ?_⟩, Nat.lt_of_lt_of_le slot h.grows.size, loc⟩
  · rintro σ t sat ⟨ok, rfl⟩
    obtain ⟨τ, model, agree, _⟩ := h.complete σ () sat ok
    exact ⟨τ, model, agree, agree i slot⟩
  rintro ⟨σ, _, sat, ok, _⟩ τ model
  exact ⟨h.sound ⟨σ, (), sat, ok⟩ τ model, rfl⟩

def FromAnchor (t : Option Ty) (ty : Ty) := ∀ a, t = some a → ty = a

theorem allocate_reads {q : Snapshot old} (b : bounded q) (anchor : Option Ty) :
    Reads q (allocate anchor q) (fun _ t => FromAnchor anchor t) := by
  let v := width q
  let f := q.forest.push anchor
  let z := {q with forest := f}
  change Reads q (v, z) _
  have size : width z = v + 1 := Array.size_push ..
  have models (σ) : fits z σ ↔ fits q σ ∧ FromAnchor anchor (σ v) := push_fits ..
  have g : Growth q z := ⟨rfl, by rw [size]; exact Nat.le_succ v, push_bound _ _ b, rfl,
    fun _ x => x, fun σ sat => ((models σ).mp sat).1⟩
  refine ⟨⟨g, ?_, fun _ σ m => ((models σ).mp m).2⟩, by change v < width z; omega, rfl⟩
  intro σ t sat ok
  let τ := fun i => if i = v then t else σ i
  have same : AgreesOn (width q) σ τ := fun i bound => by simp [τ, v, Nat.ne_of_lt bound]
  have hit : τ v = t := by simp [τ]
  exact ⟨τ, (models τ).mpr ⟨fits_of_agrees sat b same, hit.symm ▸ ok⟩, same, hit⟩

theorem observe_keeps {q : Snapshot old} (b : bounded q) (i : Var) :
    let z := (observe i q).2
    Establishes q z (fun _ => True) ∧ z.locals = q.locals := by
  let z := (observe i q).2
  have p := (q.forest.find i).preserves
  have size : width z = width q := p.size
  have sched : z.pending.queue.todo = q.pending.queue.todo := by
    change (if (observe i q).1.isNone then q.pending.subscribe (q.forest.find i).index else q.pending).queue.todo = _
    split
    · exact subscribe_todo ..
    · rfl
  have g : Growth q z := ⟨rfl, Nat.le_of_eq size.symm, p.bounded b, rfl, by rw [sched]; exact fun _ ok => ok,
    fun σ model => (p.models σ).mp model⟩
  exact ⟨⟨g, fun σ _ m _ => ⟨σ, (p.models _).mpr m, AgreesOn.refl _ _, rfl⟩, fun _ _ _ => True.intro⟩, rfl⟩

private theorem learn_todo (q : Snapshot old) (i j : Var) :
    q.pending.queue.todo ⊆ (learn i j q).2.pending.queue.todo := by
  change q.pending.queue.todo ⊆ (match (q.forest.learn i j).2 with
    | .unchanged => q.pending
    | .typed k => q.pending.wake k
    | .joined r c => q.pending.join r c).queue.todo
  split
  · exact fun _ mem => mem
  · exact wake_todo ..
  · rw [join_todo]
    exact fun _ mem => mem

theorem learn_establishes {q : Snapshot old} (b : bounded q) (i j : Var) (hi : i < width q) (hj : j < width q) :
    Establishes q (learn i j q).2 (fun σ => σ i = σ j) := by
  let z := (learn i j q).2
  rcases learn_correct q.forest i j b hi hj with ok | ⟨clash, kept, _⟩
  · have g : Growth q z := ⟨rfl, Nat.le_of_eq ok.1.symm, ok.2.1, rfl, learn_todo .., fun σ sat => ((ok.2.2 σ).mp sat).1⟩
    exact ⟨g, fun σ _ sat same => ⟨σ, (ok.2.2 σ).mpr ⟨sat, same⟩, AgreesOn.refl _ _, rfl⟩,
      fun _ σ sat => ((ok.2.2 σ).mp sat).2⟩
  · have g : Growth q z := ⟨rfl, Nat.le_of_eq kept.size.symm, kept.bounded b, rfl, learn_todo ..,
      fun σ sat => (kept.models σ).mp sat⟩
    exact ⟨g, fun σ _ sat same => (clash σ sat same).elim, fun ⟨σ, _, sat, same⟩ => (clash σ sat same).elim⟩

theorem attach_reads {q : Snapshot old} (b : bounded q) (i : Var) (hi : i < width q)
    (slots : Allocated (width q) expected) :
    Reads q (attach i expected q) (fun σ t => σ i = t ∧ Matches expected σ t) := by
  cases expected with
  | none => exact (Reads.pure b i hi).congr (by simp [Matches])
  | some j =>
    have h := (learn_establishes b i j hi (slots j rfl)).read rfl hi
    apply h.congr
    intro σ t
    simp only [Matches, Option.some.injEq, forall_eq']
    constructor
    · exact fun ⟨e, f⟩ => ⟨f, e.symm.trans f⟩
    · exact fun ⟨e, f⟩ => ⟨e.trans f.symm, e⟩

/-- The last operation of most expression forms connects their value to
    an incoming result or formal slot. -/
theorem Reads.attach (h : Reads q pair rule) (slots : Allocated (width q) expected) :
    Reads q (PrivateInputs.attach pair.1 expected pair.2) (fun σ t => rule σ t ∧ Matches expected σ t) := by
  have k := attach_reads h.grows.bounded pair.1 h.allocated (slots.grow h.grows.size)
  have both := h.then (next := fun σ x y => x = y ∧ Matches expected σ y) k (by
    intro σ τ same
    dsimp only
    rw [slots.stable _ _ same])
  exact both.congr (by
    intro σ t
    constructor
    · rintro ⟨a, ok, rfl, want⟩
      exact ⟨ok, want⟩
    · exact fun ⟨ok, want⟩ => ⟨t, ok, rfl, want⟩)

end ViveProofs.Inference.Discovery
