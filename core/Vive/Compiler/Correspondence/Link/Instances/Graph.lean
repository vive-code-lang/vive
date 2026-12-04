-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Instances.Body
import Vive.Analysis.Reachable

/-! A closed relation of procedure pairs can link recursive instances
and multiple concrete specializations of the same named helper. -/
namespace Vive.Compiler.Correspondence.Link.Instances
open Core Analysis.Reachable

def edges (p q : Checked) (key : Pair) : Result (List Pair) := do
  let some a := p.findProc? key.1 | throw s!"missing named worker '{key.1}'"
  let some b := q.findProc? key.2 | throw s!"missing selected worker '{key.2}'"
  if Body a b then return calls a b
  throw s!"{key.1} and {key.2} have different instruction or entry semantics"

structure Related (keys : List Pair) (a b : CheckedProc) : Prop where
  body : Body a b
  callees : ∀ pair ∈ calls a b, pair ∈ keys

def Valid (p q : Checked) (keys : List Pair) := ∀ key ∈ keys,
  ∃ a b, p.findProc? key.1 = some a ∧ q.findProc? key.2 = some b ∧ Related keys a b

def Fixed (p : Checked) (keys : List Pair) := ∀ key ∈ keys,
  (p.findProc? key.1).any (·.decl.nativeLeaf.isSome) → key.1 = key.2

instance : Decidable (Fixed p keys) := by unfold Fixed; infer_instance

structure Certificate (p q : Checked) (key : Pair) where
  keys : List Pair
  contains : key ∈ keys
  valid : Valid p q keys

private theorem included (found : reachableFromRoots [key] (edges p q) = .ok keys) :
    key ∈ keys ∧ Valid p q keys := by
  obtain ⟨_,reach,closed⟩ := reachableFromRoots_exact found
  refine ⟨(reach key).mpr (.root (by simp)),?_⟩
  intro entry seen
  obtain ⟨ks,run,ok⟩ := closed entry seen
  unfold edges at run
  cases left : p.findProc? entry.1 <;> rw [left] at run <;> try contradiction
  cases right : q.findProc? entry.2 <;> rw [right] at run <;> try contradiction
  dsimp only at run
  split at run <;> try contradiction
  cases run
  exact ⟨_,_,rfl,rfl,by assumption,ok⟩

def certify (p q : Checked) (key : Pair) : Result (Certificate p q key) :=
  match found : reachableFromRoots [key] (edges p q) with
  | .error why => .error why
  | .ok keys => .ok ⟨keys,(included found).1,(included found).2⟩

theorem Certificate.bodies (check : Certificate p q key) (a_ : p.findProc? key.1 = some a)
    (b_ : q.findProc? key.2 = some b) : Related check.keys a b := by
  obtain ⟨_,_,first,second,same⟩ := check.valid _ check.contains
  cases Option.some.inj (a_.symm.trans first)
  cases Option.some.inj (b_.symm.trans second)
  exact same

end Vive.Compiler.Correspondence.Link.Instances
