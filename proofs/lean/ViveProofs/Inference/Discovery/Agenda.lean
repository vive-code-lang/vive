-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Exact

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

/-- Initial annotations and source equations occupy the original signature
    cells. No declaration gets a separate copy at any of its callers. -/
def Solution (q : Problem) (ds : Array Decl) (req : Requirements) (σ : Assignment) :=
  Model q.store σ ∧ All ds req σ

structure Exact (q : Problem) (ds : Array Decl) (req : Requirements) (forest : Forest) : Prop where
  bounded : Bounded forest.nodes
  size : q.store.size ≤ forest.nodes.size
  sound : ∀ σ, Fits forest.nodes σ → Solution q ds req σ
  complete : ∀ σ, Solution q ds req σ → ∃ τ, Fits forest.nodes τ ∧ AgreesOn q.store.size σ τ

def facts (req : Requirements) (d : Decl) := [Conditional.Clause.fact (req d)]

theorem Scans.conditional (h : Scans lang n ds req) : Conditional.Scans lang n ds (facts req) :=
  ⟨fun d mem => by simpa [Conditional.Scoped,Conditional.Clause.scoped,facts] using h.stable d mem,
    fun q same size bound blank i ix => .fact size (h.stable _ (Array.getElem_mem ix)) (h.body q same size bound blank i ix)⟩

theorem factual (q : Problem) (ds : Array Decl) (req : Requirements) :
    Conditional.ModelSet q ds (facts req) = Solution q ds req := by
  funext σ
  apply propext
  constructor
  · intro h
    have all := Conditional.closed (Model q.store) ds (facts req)
    exact ⟨all.initial σ h,fun d mem => all.all d mem _ (.head _) σ h⟩
  · intro h
    exact Conditional.realized h.1 (by simpa [All,facts,Conditional.Clause.realized] using h.2)

theorem Exact.resolution (h : Exact q ds req f) : Conditional.Resolution q.store.size (Solution q ds req) f :=
  ⟨h.bounded,h.size,h.sound,h.complete⟩

theorem discover_exact (spec : Scans (language (context q)) q.store.size ds req)
    (bound : Bounded q.store.forest.nodes) (compatible : ∃ σ, Solution q ds req σ) :
    Exact q ds req (discover q ds) := by
  have eq := factual q ds req
  have h := Conditional.discover_exact spec.conditional bound (by rw [eq];exact compatible)
  unfold Conditional.Exact at h
  rw [eq] at h
  exact ⟨h.bounded,h.size,h.sound,h.complete⟩

def reported (f : Forest) (i : Var) := (Unification.cell f.nodes (f.find i).index).type

theorem Exact.principal (h : Exact q ds req f) (slot : i < q.store.size) (ty : Ty) :
    reported f i = some ty ↔ ∀ σ, Solution q ds req σ → σ i = ty :=
  h.resolution.principal slot ty

theorem Exact.free (h : Exact q ds req f) (unknown : reported f i = none) (ty : Ty) :
    ∃ σ, Solution q ds req σ ∧ σ i = ty := h.resolution.free unknown ty

/-- Changing the work order, even repeating a declaration, gives the
    same answers on the original signature cells. -/
theorem Exact.order_independent (h : Exact q ds req f) (k : Exact q es req g)
    (members : ∀ d, d ∈ ds ↔ d ∈ es) (slot : i < q.store.size) : reported f i = reported g i := by
  have same : Solution q ds req = Solution q es req := by
    funext σ
    exact propext (by simp only [Solution,All,members])
  exact h.resolution.agree k.resolution same slot

end ViveProofs.Inference.Discovery
