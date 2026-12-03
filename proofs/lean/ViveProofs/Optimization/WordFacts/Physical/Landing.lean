-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Needs

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

instance : LawfulBEq Exit where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

instance : LawfulBEq Edge where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp_all! [BEq.beq,instBEqEdge]
    exact eq_of_beq h.2
  rfl := by
    intro a
    cases a <;> simp! [BEq.beq,instBEqEdge]
    exact beq_self_eq_true _

theorem unrestricted : Satisfies none x := fun _ _ h => by cases h

def Supplied (c : Context) (e : Edge) (v : SSA.Value) (x : UInt64) := Origin c v x ∧ Guarded c e v x
def Lands (c : Context) (dst : Nat) (key : SSA.Value) (e : Edge) (v : SSA.Value) :=
  ∀ x, Supplied c e v x → At c dst key x

private def previous (c : Context) (v : SSA.Value) : Edge → Option Predicate
  | .entry => none
  | .from pc _ => sitePredicate c pc v

private theorem directions (h : Guarded c e v x) :
    Satisfies (previous c v e) x ∧ Satisfies (edgePredicate c.p e v) x := by
  cases e <;> first | exact h | exact ⟨unrestricted,unrestricted⟩

private abbrev forwards (c : Context) (dst : Nat) (key : SSA.Value) (edge : Edge) :=
  let next := sitePredicate c dst key
  next = none ∨ next = previous c key edge ∨ next = edgePredicate c.p edge key

private theorem forward (h : forwards c dst key e) : Lands c dst key e key := by
  intro x value
  obtain ⟨a,b⟩ := directions value.2
  refine ⟨value.1,?_⟩
  rcases h with h | h | h <;> rw [h] <;> first | exact unrestricted | assumption

private theorem joined {c : Context} {p : Parameter} {dst : Nat} {key : SSA.Value} (par : key = .param dst slot)
    (found : c.params[key]? = some p) (src : (edge,v) ∈ p.incoming) : Lands c dst key edge v := by
  rintro x ⟨birth,ok⟩
  unfold At
  rw [par] at found ⊢
  refine ⟨.create ?_,?_⟩
  · intro prm hit
    cases Option.some.inj (found.symm.trans hit)
    exact ⟨edge,v,src,birth,ok⟩
  · simp [sitePredicate,Satisfies]

private def forJoin (c : Context) (dst : Nat) (key : SSA.Value) (edge : Edge) : Option {v // Lands c dst key edge v} :=
  match key with
  | .param point slot =>
    if same : point = dst then
      match par : c.params[SSA.Value.param point slot]? with
      | some p =>
        match row : p.incoming.find? (·.1 == edge) with
        | some (e,v) =>
          have here : e = edge := by simpa using List.find?_some row
          some ⟨v,joined (slot := slot) (by rw [same]) par (here ▸ List.mem_of_find?_eq_some row)⟩
        | none => none
      | none => none
    else none
  | _ => none

/-- At the definition of a join, follow precisely the incoming name of
the traversed edge. Elsewhere the dynamic name is forwarded. -/
def land (c : Context) (dst : Nat) (key : SSA.Value) (edge : Edge) : Option {v // Lands c dst key edge v} :=
  (forJoin c dst key edge).orElse fun _ =>
    if ok : forwards c dst key edge then some ⟨key,forward ok⟩ else none

end ViveProofs.Optimization.WordFacts.Physical
