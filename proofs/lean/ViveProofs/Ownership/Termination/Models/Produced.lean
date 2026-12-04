-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Body
import ViveProofs.Ownership.Termination.Propagation.Builtin

/-!
# Inferring a private resource representation from a constructor

A producer's successful responses describe a finite family of
possible shapes at a public output position. A synthetic
nominal predicate denotes this family. It is established
from the actual producer and can be required by another
operation on a transferred resource.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

namespace Produced
open Propagation (Fact Holds Store Invocation Fits)

def known : Fact → Bool | .any | .vacant => false | _ => true

theorem live (fit : Holds f x) (yes : known f) : ∃ v, x = some v := by
  cases fit <;> first | contradiction | exact ⟨_,rfl⟩

def domain (fs : List Fact) : Nominal := fun _ v => ∃ f ∈ fs, Holds f (some v)

def position (i : Nat) : Shape := [[[⟨.slot i,.nominal (.named "constructed")⟩]]]

theorem located (fs : List Fact) (s : Slots) :
    Agrees (position i) (domain fs) s ↔ ∃ v, s[i]! = some v ∧ ∃ f ∈ fs, Holds f (some v) := by
  simp [position,Agrees,Results.Profile.holds,Results.Format.holds,Results.Clause.holds,Results.Fact.holds,Results.Place.read,
    Results.Kind.holds,domain]

def analyze (g : Checked) (name : String) (s : Store) :=
  (Propagation.call (Propagation.inspect (checkWorkers g) Propagation.builtin 256) name s).run.run' 20000

def any (src : Meaning) (name : String) : Store := Array.replicate (src.program.contracts name).width Fact.any

def outputs (xs : Propagation.Options Bool) (i : Nat) := xs.filterMap fun (ok,s) => if ok then some s[i]! else none

structure Producer (src : Meaning) where
  key : String
  slot : Nat
  type : Vive.Core.Ty
  result : Invocation src.suppliers key (any src key)
  public_ : (src.program.contracts key).projection.contains slot
  present : (outputs result.replies slot).all known

def Producer.family (p : Producer src) := (Propagation.reduce (Propagation.matchFact 32) (outputs p.result.replies p.slot)).kept

def Producer.output (p : Producer src) : Contract := ⟨[],fun b => if b then position p.slot else []⟩

theorem Producer.created (p : Producer src) : Implements src (domain p.family) p.key p.output := by
  intro args _ size
  have fit : Fits (any src p.key) args := by rw [any,←size]; exact Fits.unknown args
  refine ⟨p.result.quiet fit,?_⟩
  intro b out reply
  cases b
  · exact emptySlots
  obtain ⟨s,hit,matching⟩ := p.result.answers fit reply
  have shape_ : s[p.slot]! ∈ outputs p.result.replies p.slot := List.mem_filterMap.mpr ⟨_,hit,rfl⟩
  have kept : s[p.slot]! ∈ p.family := (Propagation.reduce _ _).all _ shape_
  have h := matching.at_ p.slot
  obtain ⟨v,hv⟩ := live h (List.all_eq_true.mp p.present _ shape_)
  apply (located _ _).mpr
  refine ⟨v,?_,_,kept,hv ▸ h⟩
  rw [Exact.Projection.slot,if_pos p.public_,hv]

def one (n i : Nat) (f : Fact) : Store := Array.ofFn fun j : Fin n => if j.val = i then f else .any

theorem assigned (width : t.size = n) (h : Holds f t[i]!) : Fits (one n i f) t := by
  apply Fits.of_each (by simp [one,width])
  intro j bound
  rw [getElem!_pos (one n i f) j bound]
  simp only [one,Array.getElem_ofFn]
  by_cases yes : i = j
  · subst j; simpa using h
  · rw [if_neg (Ne.symm yes)]; exact .any

def required (i : Nat) : Contract := ⟨position i,fun _ => []⟩

def accepts (src : Meaning) (name : String) (i : Nat) (fs : List Fact) :
    Option (PLift (Implements src (domain fs) name (required i))) := do
  let n := (src.program.contracts name).width
  let check := fun f => (analyze src.suppliers name (one n i f)).toOption.map fun proof =>
    (⟨fun s size hit => proof.quiet (assigned size hit)⟩ : PLift (∀ s : Slots, s.size = n → Holds f s[i]! → QuietAt src.suppliers name s))
  let ⟨every⟩ ← collect check fs
  return ⟨by
    intro s h width
    obtain ⟨v,hit,f,found,ok⟩ := (located fs s).mp h
    exact ⟨every _ found _ width (by rw [hit]; exact ok),fun _ => emptySlots⟩⟩

def candidate (src : Meaning) (key : String) (slot : Nat) (type : Vive.Core.Ty) : Option (Producer src) := do
  if public_ : (src.program.contracts key).projection.contains slot then
    let result ← (analyze src.suppliers key (any src key)).toOption
    if present : (outputs result.replies slot).all known then
      return ⟨key,slot,type,result,public_,present⟩
  none

end Produced

end ViveProofs.Ownership.Termination.Models
