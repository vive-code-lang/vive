-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! A finite decision diagram groups concrete inputs by their
    observed comparisons. Each leaf records the output and only
    the comparisons that its own path establishes. -/
namespace Vive.Core.Reference.Library.Adapter

inductive Diagram (T A : Type) where
  | leaf (v : A)
  | branch (test : T) (yes no : Diagram T A)

namespace Diagram
variable {T A : Type}

structure Trail (T A : Type) where
  value : A
  tests : List (T × Bool)
  deriving DecidableEq

abbrev Trail.Answer (t : Trail T A) (q : T) := {b : Bool // (q,b) ∈ t.tests}

/-- Find a recorded comparison. Even on an infeasible trail containing both
    answers, prefer true. Each recorded test is compared at most once. -/
def Trail.answer? [DecidableEq T] (t : Trail T A) (q : T) : Option (t.Answer q) :=
  scan t.tests (fun _ h => h) none
where
  scan : (xs : List (T × Bool)) → xs ⊆ t.tests → Option (t.Answer q) → Option (t.Answer q)
    | [], _, seen => seen
    | (k,b)::xs, sub, seen =>
      let next := scan xs (fun _ h => sub (List.mem_cons_of_mem _ h))
      if eq : q = k then
        let hit : t.Answer q := ⟨b,sub (by simp [eq])⟩
        if b then some hit else next (some hit)
      else next seen

theorem Trail.answer?_eq [DecidableEq T] (t : Trail T A) (q : T) :
    (t.answer? q).map Subtype.val =
      if (q,true) ∈ t.tests then some true else if (q,false) ∈ t.tests then some false else none := by
  have h (xs : List (T × Bool)) sub seen :
      (answer?.scan t q xs sub seen).map Subtype.val =
        if (q,true) ∈ xs then some true else if (q,false) ∈ xs then some false else seen.map Subtype.val := by
    induction xs generalizing seen with
    | nil => simp [answer?.scan]
    | cons key xs ih =>
      obtain ⟨k,b⟩ := key
      by_cases eq : q = k
      · subst k; cases b <;> simp [answer?.scan,ih]
      · simp [answer?.scan,ih,eq]
  exact h _ _ none

/-- Different answers must belong to different tests. -/
abbrev Trail.consistent (t : Trail T A) :=
  t.tests.Pairwise fun x y => x.2 = y.2 ∨ x.1 ≠ y.1

def Trail.cons (p : T) (b : Bool) (t : Trail T A) := {t with tests := (p,b)::t.tests}
def trace (f : T → Bool) : Diagram T A → Trail T A
  | .leaf a => ⟨a,[]⟩
  | .branch p l r => if f p then (l.trace f).cons p true else (r.trace f).cons p false

-- Build each trail at its leaf. Visiting the right subtree first lets the left
-- prepend its trails without appending or remapping intermediate lists.
def leaves : Diagram T A → List (Trail T A)
  | .leaf a => [⟨a,[]⟩]
  | d@(.branch ..) => visit d [] []
where
  visit : Diagram T A → List (T × Bool) → List (Trail T A) → List (Trail T A)
    | .leaf a, path, rest => ⟨a,path.reverse⟩ :: rest
    | .branch p l r, path, rest => visit l ((p,true)::path) (visit r ((p,false)::path) rest)

private theorem visit_eq (d : Diagram T A) (path rest) :
    leaves.visit d path rest = (d.leaves.map fun t => {t with tests := path.reverse ++ t.tests}) ++ rest := by
  induction d generalizing path rest with
  | leaf => simp [leaves.visit,leaves]
  | branch p l r il ir =>
    rw [leaves]
    simp [leaves.visit,il,ir,List.map_map,Function.comp_def]

theorem leaves_branch (p : T) (l r : Diagram T A) :
    (branch p l r).leaves = l.leaves.map (Trail.cons p true) ++ r.leaves.map (Trail.cons p false) := by
  rw [leaves,leaves.visit,visit_eq,visit_eq,List.append_nil]
  rfl

def eval (f : T → Bool) : Diagram T A → A
  | .leaf a => a
  | .branch p l r => if f p then l.eval f else r.eval f

def bind (d : Diagram T A) (f : A → Diagram T B) := match d with
  | .leaf a => f a
  | .branch p l r => .branch p (l.bind f) (r.bind f)
theorem eval_bind (d : Diagram T A) (f : A → Diagram T B) (p : T → Bool) :
    (d.bind f).eval p = (f (d.eval p)).eval p := by
  induction d <;> simp only [bind,eval]
  split <;> assumption

theorem records (d : Diagram T A) (f) : (d.trace f).value = d.eval f := by
  induction d <;> simp only [trace,eval]
  split <;> assumption

theorem covers (d : Diagram T A) (f) : d.trace f ∈ d.leaves := by
  induction d with
  | leaf => simp [trace,leaves]
  | branch p l r il ir =>
    rw [trace,leaves_branch]
    split
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,il,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ir,rfl⟩)

theorem agrees (d : Diagram T A) (f) (h : (t,b) ∈ (d.trace f).tests) : f t = b := by
  induction d with
  | leaf => simp [trace] at h
  | branch p l r il ir =>
    rw [trace] at h
    cases e : f p <;> simp [e,Trail.cons] at h
    · rcases h with ⟨rfl,rfl⟩ | h; exact e; exact ir h
    · rcases h with ⟨rfl,rfl⟩ | h; exact e; exact il h

theorem trace_consistent (d : Diagram T A) (f) : (d.trace f).consistent := by
  apply List.pairwise_of_forall_mem_list
  rintro ⟨q,b⟩ i ⟨r,c⟩ j
  by_cases eq : b = c
  · exact .inl eq
  right
  rintro rfl
  exact eq ((d.agrees f i).symm.trans (d.agrees f j))

abbrev Leaf (d : Diagram T A) := {t // t ∈ d.leaves}
def choose (d : Diagram T A) (f : T → Bool) : d.Leaf := ⟨d.trace f,d.covers f⟩
def Leaf.out {d : Diagram T A} (x : d.Leaf) := x.val.value
theorem outcome (d : Diagram T A) (f) : (d.choose f).out = d.eval f := d.records f

theorem test {d : Diagram T A} {a : d.Leaf} (eq : d.choose f = a) (h : (t,b) ∈ a.val.tests) : f t = b := by
  subst a; exact d.agrees f h

end Diagram

end Vive.Core.Reference.Library.Adapter
