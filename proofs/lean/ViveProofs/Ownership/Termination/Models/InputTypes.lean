-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Deployment
import Vive.Core.Reference.FrameOccupancy.Projection

/-!
# Input requirements implied by declared physical types

The source theorem records the requirements of an invocation
on arbitrary physical inputs. Once a caller supplies the
declared types, a word role follows from the corresponding
slot, record member or dereferenced value. The residual list
describes exactly the remaining requirements for that caller.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open Results (Place)
open FrameOccupancy.Composition (Inputs layout Layout Shaped)

namespace InputTypes

def member (rs : List Record) (i : Nat) : Layout → Option Layout
  | .product ts => (ts[i]?).map (layout rs)
  | _ => none

def target (rs : List Record) : Layout → Option Layout
  | .reference t => some (layout rs t)
  | _ => none

def selected (rs : List Record) (d : Proc) : Place → Option Layout
  | .slot i => d.args[i]?.bind fun s => if s.live then some (layout rs s.ty) else none
  | .field p i => (selected rs d p).bind (member rs i)
  | .deref p => (selected rs d p).bind (target rs)

theorem memberValue (sh : Shaped rs ty v) (sel : member rs i ty = some t) :
    ∃ x, Results.fieldAt i (some v) = some x ∧ Shaped rs t x := by
  cases sh <;> try contradiction
  rename_i ts fields len items
  obtain ⟨a,declared,rfl⟩ := Option.map_eq_some.mp sel
  have b : i < fields.length := len ▸ (List.getElem?_eq_some_iff.mp declared).1
  exact ⟨fields[i],getElem?_pos fields i b,Shaped.field (.product len items) declared (getElem?_pos fields i b)⟩

theorem targetValue (sh : Shaped rs ty v) (sel : target rs ty = some t) :
    ∃ x, Results.targetOf (some v) = some x ∧ Shaped rs t x := by
  cases sh <;> try contradiction
  cases Option.some.inj sel
  exact ⟨_,rfl,by assumption⟩

theorem position (input : Inputs rs d args) (h : selected rs d at_ = some ty) :
    ∃ v, at_.read args = some v ∧ Shaped rs ty v := by
  induction at_ generalizing ty with
  | slot i =>
    obtain ⟨a,declared,live⟩ := Option.bind_eq_some.mp h
    split at live
    next ok => cases Option.some.inj live; exact input.stored _ _ declared ok
    next => contradiction
  | field p i ih =>
    obtain ⟨k,prior,good⟩ := Option.bind_eq_some.mp h
    obtain ⟨v,read,shape⟩ := ih prior
    simpa only [Place.read,read] using memberValue shape good
  | deref p ih =>
    obtain ⟨k,prior,good⟩ := Option.bind_eq_some.mp h
    obtain ⟨v,read,shape⟩ := ih prior
    simpa only [Place.read,read] using targetValue shape good

def known (rs : List Record) (d : Proc) (r : Requirement) :=
  decide (r.model = "word" ∧ selected rs d r.place = some .word)

theorem declared (typed : Inputs rs d args) (h : known rs d r) : r.holds args := by
  obtain ⟨word,selected⟩ := of_decide_eq_true h
  obtain ⟨v,read,shape⟩ := position typed selected
  cases shape
  simp only [Requirement.holds,Requirement.fact,word,↓reduceIte,Results.Fact.holds,Results.Kind.holds]
  exact ⟨_,read,Vive.Compiler.Correspondence.Lexical.Domain.contains_word _⟩

def residual (rs : List Record) (d : Proc) (full : List Requirement) := full.filter (!known rs d ·)

theorem residual_iff (typed : Inputs rs d args) :
    Satisfies (residual rs d full) args ↔ Satisfies full args := by
  constructor
  · intro h r mem
    by_cases ok : known rs d r
    · exact declared typed ok
    · exact h r (List.mem_filter.mpr ⟨mem,by simp [ok]⟩)
  · exact fun all r h => all r (List.mem_filter.mp h).1

end InputTypes

open ViveProofs.Expressions.Resources (CompiledDiverges)

variable {c : ViveProofs.Expressions.Resources.Certificate t input name dest}

def Certificate.residual (proof : Certificate c.meaning name) :=
  InputTypes.residual c.graph.records c.verified.worker.decl proof.inputs

theorem Certificate.deployedTyped (proof : Certificate c.meaning name) (typed : c.accepts args oracle)
    (roles : Satisfies (proof.residual (c := c)) args) : ¬ CompiledDiverges input dest policy oracle args mem host :=
  proof.deployed c typed ((InputTypes.residual_iff typed.1).mp roles)

theorem Certificate.declared (proof : Certificate c.meaning name) (typed : c.accepts args oracle)
    (complete : proof.residual (c := c) = []) : ¬ CompiledDiverges input dest policy oracle args mem host :=
  proof.deployedTyped typed (by simp [complete,Satisfies])

end ViveProofs.Ownership.Termination.Models
