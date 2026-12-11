-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Walk

namespace ViveProofs.Optimization.Elision
open Vive.Core Optimizer.Elision

/-- At an empty entry, obviousness alone establishes both properties.
    Entailment and instruction reduction preserve them. -/
private def Possible (plain : Bool) (f : Form) :=
  f.terms.any Terms.negativeSize = false ∧ (plain = true → f.terms = [] → 0 ≤ f.offset)

private theorem lower_sizes (h : Form.lower xs = some n) : xs.any Terms.negativeSize = false := by
  induction xs generalizing n with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨x,c⟩ := pair
    simp only [Form.lower,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,head,_,rest,_⟩ := h
    cases x <;> simp [Terms.negativeSize,ih rest,Form.lowerTerm] at head ⊢
    omega

private theorem entails (prior : ∀ g ∈ row, Possible plain g)
    (known : Row.entails row g) : Possible plain g := by
  rcases Bool.or_eq_true_iff.mp known with yes|hit
  · cases h : Form.lower g.terms with
    | none => simp [Form.obvious,h] at yes
    | some k =>
      exact ⟨lower_sizes h, fun _ e => by simpa [Form.obvious,e,Form.lower] using yes⟩
  · obtain ⟨f,mem,both⟩ := List.any_eq_true.mp hit
    obtain ⟨lo,terms⟩ := Bool.and_eq_true_iff.mp both
    have same := beq_iff_eq.mp terms
    obtain ⟨a,b⟩ := prior f mem
    exact ⟨same ▸ a,fun yes h => Int.le_trans (b yes (same.trans h)) (of_decide_eq_true lo)⟩

private theorem reduce (r : Rule) (rule : r ∈ Rule.instruction n op ok)
    (plainHints : plain = true → hints = []) (selected : k ∈ r.factors g hints)
    (hit : r.reduce g changed k = some required)
    (previous : ∀ f ∈ required, Possible plain f) : Possible plain g := by
  have preserve (f : Form) (mem : f ∈ [r.before,r.after,r.needs]) (x : Form)
      (out : (x.plus f (-(k:Int))).terms.any Terms.negativeSize = false) :
      x.terms.any Terms.negativeSize = false := by
    unfold Form.plus at out; split at out
    · exact out
    · exact Terms.add_sizes _ _ (Rule.instruction_sizes _ _ _ _ rule _ mem) (by omega) out
  constructor
  · unfold Rule.reduce at hit
    dsimp only at hit
    split at hit <;> try contradiction
    let need := (g.plus r.after (-(k:Int))).plus r.before (-(k:Int))
    have h : Possible plain need := by
      split at hit <;> cases hit <;> exact previous _ (by simp [need])
    exact preserve _ (by simp) _ (preserve _ (by simp) _ h.1)
  · intro yes empty
    have e : g = .literal g.offset := by cases g; cases empty; rfl
    rw [e,plainHints yes,Rule.factors_literal] at selected
    contradiction

private theorem instruction (edge : (dst,e) ∈ edges len inputs inst) (rule : r ∈ e.rules) :
    ∃ op ok, r ∈ Rule.instruction len op ok := by
  cases inst with
  | ret _ | fault => contradiction
  | jump _ =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp edge)
    simp at rule
  | step op _ _ =>
    rcases List.mem_cons.mp edge with h|h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj h
      exact ⟨op,true,rule⟩
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨op,false,rule⟩

/-- Syntactic reachability within the scope of a checked table. -/
inductive Reached (p : CheckedProc) (inputs : Frames) (scope : Scope) : Nat → Prop where
  | enter : Reached p inputs scope scope.start
  | next : Reached p inputs scope pc → scope.member pc → scope.member dst →
      p.code[pc]? = some op → (dst,e) ∈ edges p.decl.slots.length inputs op →
      Reached p inputs scope dst

/-- The two structural exclusions cannot prune a goal justified by any
    closed table at a reachable site, including on cyclic paths. -/
theorem excludes_false (valid : closed p inputs scope hints rows)
    (path : Reached p inputs scope pc) (used : (rows.getD pc []).entails g) :
    scope.excludes hints g = false := by
  by_cases empty : scope.entry = []
  · have all : ∀ f ∈ rows.getD pc [], Possible hints.isEmpty f := by
      clear used
      induction path with
      | enter =>
        intro f mem
        exact entails (by simp [empty]) (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 _ mem)
      | next _ src target code edge prior =>
        intro f mem
        obtain ⟨needs,chosen,proof⟩ := closed_next valid src target code edge f mem
        have prev := fun f h => entails prior (proof f h)
        obtain ⟨_,_,⟨_,rfl⟩|⟨r,rule,_,factor,done⟩⟩ := Edge.alternative chosen
        · exact prev _ (by simp)
        · obtain ⟨_,_,member⟩ := instruction edge rule
          exact reduce r member Std.HashMap.getD_of_isEmpty factor done prev
    obtain ⟨sizes,offset⟩ := entails all used
    by_cases terms : g.terms = []
    · simpa [Scope.excludes,empty,terms] using fun yes => offset yes terms
    · simp [Scope.excludes,empty,terms,sizes]
  · simp [Scope.excludes,empty]

end ViveProofs.Optimization.Elision
