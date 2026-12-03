-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Resume

/-!
# Inductive assertions for nominal values in loop-carried slots

An assertion refers to the current contents of physical slots. For
each incoming state, the reader checks that every claimed word exists
and the predicates follow from that state's facts. Loop bodies begin
with fresh symbols for those words and the established predicates.
-/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference

structure Invariant where
  size : Nat
  words : List Nat
  claims : List Plan

namespace Invariant
variable {entry : Plan} {b : Bindings entry}

private def keep (b : Bindings entry) : List Plan → Bindings entry
  | [] => b
  | t::ts =>
    match subst b.homes 0 t with
    | none => keep b ts
    | some p => keep (b.require p) ts

private theorem kept (h : Known b slots w) {ts : List Plan} (all : ∀ p ∈ ts, p.run (payload slots 0)) :
    Known (keep b ts) slots w := by
  induction ts generalizing b with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    unfold keep
    cases e : subst b.homes 0 t
    · exact ih h rest
    · rw [← subst_sound h.env e] at first
      exact ih (h.require first) rest

def binding (inv : Invariant) (entry : Plan) :=
  let empty := Bindings.initial entry (Array.replicate inv.size none)
  keep (reserve empty inv.words) inv.claims

private def known (b : Bindings entry) (i : Nat) := b.homes[i]?.join.isSome

private def accepted (b : Bindings entry) (p : Plan) :=
  (subst b.homes 0 p).any (entails b.context b.facts)

def applies (inv : Invariant) (b : Bindings entry) :=
  inv.size == b.homes.size && inv.words.all (known b) && inv.claims.all (accepted b)

def refine (inv : Invariant) (b : Bindings entry) : Invariant :=
  ⟨inv.size,inv.words.filter (known b),inv.claims.filter (accepted b)⟩

def count (inv : Invariant) := inv.words.length + inv.claims.length

theorem covers (h : Known b slots w) (pass : applies inv b) : Covers (binding inv entry) slots := by
  simp only [applies,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at pass
  obtain ⟨⟨size,words⟩,goals⟩ := pass
  have empty : Knows w (Array.replicate inv.size none) slots := by
    refine ⟨by simpa [size] using h.env.size,?_⟩
    intro i a hit
    simp only [Array.getElem?_replicate] at hit
    split at hit <;> cases hit
  have held : Filled slots inv.words := by
    intro i hit
    obtain ⟨a,value⟩ := Option.isSome_iff_exists.mp (words i hit)
    exact ⟨_,h.env.cell i a value⟩
  obtain ⟨z,k⟩ := reserved (s := Bindings.initial entry _) ⟨w,Known.initial h.valid empty⟩ held
  refine ⟨z,kept k ?_⟩
  intro p inside
  have ok := goals p inside
  cases goal : subst b.homes 0 p <;> simp [accepted,goal] at ok
  rw [← subst_sound h.env goal]
  exact entails_sound ok h.context h.path

mutual
  private def parts : Shape → List Shape
    | .empty => []
    | .scalar d => [.scalar d]
    | .product h t => parts h ++ parts t
    | .variant arms => .variant arms :: alternatives arms

  private def alternatives : Arms → List Shape
    | .last a => parts a
    | .more a rest => parts a ++ alternatives rest
end

private def requirements : Plan → List Plan
  | .skip => []
  | .both a b => requirements a ++ requirements b
  | t => [t]

/-- Try the domain bounds and the joint constructor predicates in the
declared shapes at each possible physical location. The loop reader
retains assertions established on entry and every backedge. -/
def propose (size : Nat) (shapes : List Shape) : Invariant :=
  let same (a b : Shape) := a.width == b.width && a.plan 0 == b.plan 0
  let fields := @List.eraseDups Shape ⟨same⟩ (shapes.flatMap parts)
  let words := List.range size
  let claims := words.flatMap fun base =>
    let fit := fields.filter (fun f => base + f.width ≤ size)
    (fit.flatMap fun f => requirements (f.plan base)).eraseDups
  ⟨size,words,claims⟩

end Invariant
end Vive.Compiler.ValueABI.Results
