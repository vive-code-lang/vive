-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Edges
import ViveProofs.Inference.Bodies.Replacements.Table
import ViveProofs.Inference.Headers.Support
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Value
import ViveProofs.Inference.Bodies.Conversions.Groups.Language

/-! The declarations used by a private probe keep the
    procedure table of the entering group. A compatible
    expression typing justifies lookup and arity at every
    unambiguous call and yields the probe's syntax profile. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot Data)
open Discovery (language width)

open Conversions.DiscoveryRules (Resolves contract_)

def Selected (lang : Discovery.Language) (plan : Conversions.Heads) (n : Token) :=
  Discovery.Unambiguous lang n ∧
    match plan.target n with
    | none => ∃ f, Calls.Named lang.calls n (.procedure f)
    | some t => Calls.Named lang.calls n (.conversion t)

structure Input (plan : Conversions.Heads) (q : Data) : Prop where
  bounds : Discovery.bounded q
  headers : Discovery.Headers (width q) (language q)
  locals : Discovery.Locals q
  edges : BoundedEdges q
  heads : ∀ n, plan.allowed n → Selected (language q) plan n

def keys (q : Data) := q.locals.toList.map Prod.fst

theorem keys_iff (q : Data) (k : String) : k ∈ keys q ↔ ∃ i, q.locals[k]? = some i := by
  rw [←Option.isSome_iff_exists]
  simp [keys,Std.TreeMap.mem_iff_isSome_getElem?]

theorem Input.inputs (h : Input plan q) : Discovery.Inputs (language q) (keys q) q :=
  ⟨rfl,h.bounds,h.headers,h.locals,fun k mem => (keys_iff q k).mp mem⟩

theorem within (q : Data) (σ : Assignment) : Headers.NamesWithin (Discovery.named q σ) (keys q) := by
  intro k ty found
  obtain ⟨i,slot,_⟩ := Option.map_eq_some.mp found
  exact (keys_iff q k).mpr ⟨i,slot⟩

theorem Input.captures (h : Input plan q) : Captures (width q) (fun σ => view q σ w) := captured h.headers h.locals

theorem Input.resolves (h : Input plan q) (σ : Assignment) (w : World) :
    Resolves plan (Discovery.Contract (language q) σ) (view q σ w) := by
  intro n available ins ret
  obtain ⟨_,head⟩ := h.heads _ available
  cases eq : plan.target n with
  | none =>
    rw [eq] at head
    obtain ⟨f,found⟩ := head
    have sig : q.signatures[n.text]? = some f := found.2.2
    simp [contract_,eq,view,procedures,sig]
    constructor
    · intro c
      obtain ⟨rfl,rfl⟩ := c.of_procedure found
      rfl
    · intro same
      cases same
      exact .procedure found
  | some ty =>
    rw [eq] at head
    simp [contract_,eq]
    constructor
    · intro c
      obtain ⟨v,rfl,rfl⟩ := c.of_conversion head
      exact ⟨rfl,v,rfl⟩
    · rintro ⟨rfl,v,rfl⟩
      exact .conversion head v

theorem Input.clear (h : Input plan q) (σ : Assignment) (w : World) :
    Resolves plan (Headers.clear (language q) (Discovery.Contract (language q) σ)) (view q σ w) := by
  intro n head ps ret
  rw [Headers.clear,h.resolves σ w n head]
  simp only [(h.heads n head).1,true_and]

theorem Input.probe (h : Input plan q) (src : Term plan.allowed e) (term : Conversions.Value plan.target path (view q σ w) e ty hs ds) :
    Discovery.Generates (language q) (keys q) e := by
  have raw := (Conversions.DiscoveryRules.value src (h.clear σ w)).mp ⟨hs,ds,term⟩
  intro old
  exact Discovery.generates ((Headers.term_support raw).2 (keys q) (within q σ))

def Reads (plan : Conversions.Heads) (q : Data) (w : World) (path : String) (e : Expr) : Discovery.Relation Ty :=
  fun σ t => Conversions.DiscoveryRules.Accepted plan.target path (view q σ w) e t

theorem reads (h : Input plan q) (src : Term plan.allowed e) : Discovery.wanted (language q) q e = Reads plan q w path e := by
  funext σ t
  exact propext (Conversions.DiscoveryRules.value src (h.resolves σ w)).symm

end ViveProofs.Inference.Bodies.Replacements
