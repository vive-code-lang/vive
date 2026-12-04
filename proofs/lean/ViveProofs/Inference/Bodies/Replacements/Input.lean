-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Edges
import ViveProofs.Inference.Bodies.Replacements.Table
import ViveProofs.Inference.Headers.Support

/-! The declarations used by a private probe keep the
    procedure table of the entering group. A compatible
    expression typing justifies lookup and arity at every
    unambiguous call and yields the probe's syntax profile. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot Data)
open Discovery (language width)

structure Input (allowed : Token → Prop) (q : Data) : Prop where
  bounds : Discovery.bounded q
  headers : Discovery.Headers (width q) (language q)
  locals : Discovery.Locals q
  edges : BoundedEdges q
  heads : ∀ n, allowed n → Checking.Selected (language q) n

def keys (q : Data) := q.locals.toList.map Prod.fst

theorem keys_iff (q : Data) (k : String) : k ∈ keys q ↔ ∃ i, q.locals[k]? = some i := by
  rw [←Option.isSome_iff_exists]; simp [keys]

theorem Input.inputs (h : Input allowed q) : Discovery.Inputs (language q) (keys q) q :=
  ⟨rfl,h.bounds,h.headers,h.locals,fun k mem => (keys_iff q k).mp mem⟩

theorem within (q : Data) (σ : Assignment) : Headers.NamesWithin (Discovery.named q σ) (keys q) := by
  intro k ty found
  obtain ⟨i,slot,_⟩ := Option.map_eq_some.mp found
  exact (keys_iff q k).mpr ⟨i,slot⟩

theorem Input.captures (h : Input allowed q) : Captures (width q) (fun σ => view q σ w) := captured h.headers h.locals

theorem Input.resolves (h : Input allowed q) (σ : Assignment) (w : World) :
    Declarations.Resolves allowed (Discovery.Contract (language q) σ) (view q σ w) := by
  intro n head ins ret
  obtain ⟨_,f,found⟩ := h.heads _ head
  have sig : q.signatures[n.text]? = some f := found.2.2
  change _ ↔ procedures q σ n.text = _
  simp only [procedures,sig,Option.map_some,Option.some.injEq]
  constructor
  · intro c
    obtain ⟨rfl,rfl⟩ := c.of_procedure found
    rfl
  · intro eq
    cases eq
    exact .procedure found

theorem Input.clear (h : Input allowed q) (σ : Assignment) (w : World) :
    Declarations.Resolves allowed (Headers.clear (language q) (Discovery.Contract (language q) σ)) (view q σ w) := by
  intro n head ps ret
  rw [Headers.clear,h.resolves σ w n head]
  simp only [(h.heads n head).1,true_and]

theorem Input.probe (h : Input allowed q) (src : Term allowed e) (term : Typed path (view q σ w) e ty ds) :
    Discovery.Generates (language q) (keys q) e := by
  have raw := (Declarations.value src (h.clear σ w)).mp ⟨ds,term⟩
  intro old
  exact Discovery.generates ((Headers.term_support raw).2 (keys q) (within q σ))

def Reads (q : Data) (w : World) (path : String) (e : Expr) : Discovery.Relation Ty :=
  fun σ t => Declarations.Accepts path (view q σ w) e t

theorem reads (h : Input allowed q) (src : Term allowed e) : Discovery.wanted (language q) q e = Reads q w path e := by
  funext σ t
  exact propext (Declarations.value src (h.resolves σ w)).symm

end ViveProofs.Inference.Bodies.Replacements
