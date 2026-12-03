-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Generics.Work
import Std.Data.HashSet.Lemmas

/-! A repeated name occupies one environment entry. Reserve one cell
    for each distinct parameter absent from the seed. The number of
    bindings stored plus the number of outstanding cells never grows.
    This bounds the workspace and cost at every successful prefix. -/
namespace ViveProofs.Cost.Generics

open Vive.Core TypeBindings
open Worklist (weight_cons)

def name? : Event → Option String
  | .inspect _ => none
  | .parameter n _ => some n

def missing (seed : Env) (es : List Event) :=
  Std.HashSet.ofList ((es.filterMap name?).filter fun n => (seed.lookup n).isNone)

def Reserved (seed : Env) (es : List Event) (names : Std.HashSet String) :=
  ∀ n t, Event.parameter n t ∈ es → seed.lookup n = none → n ∈ names

theorem reserves (seed es) : Reserved seed es (missing seed es) := by
  intro n t at_ no
  have there : n ∈ es.filterMap name? := List.mem_filterMap.mpr ⟨_,at_,rfl⟩
  simp [missing,Std.HashSet.mem_iff_contains,there,no]

private theorem drop_size {n : String} {names : Std.HashSet String} (mem : n ∈ names) :
    (names.erase n).size+1 = names.size := by
  have live := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨n,mem⟩
  rw [Std.HashSet.isEmpty_eq_size_eq_zero,beq_eq_false_iff_ne] at live
  rw [Std.HashSet.size_erase,if_pos mem]
  omega

private theorem advance (h : Reserved seed (e :: es) names) (hit : step seed e = .ok next) :
    ∃ names', Reserved next es names' ∧ next.length + names'.size = seed.length + names.size := by
  have same : Reserved seed es names := fun _ _ m => h _ _ (List.mem_cons_of_mem _ m)
  cases e with
  | inspect _ => cases Except.ok.inj hit; exact ⟨_,same,rfl⟩
  | parameter n t =>
    cases get : seed.lookup n with
    | some prev =>
      simp only [step,bindParameter,get] at hit
      split at hit <;> try contradiction
      cases Except.ok.inj hit
      exact ⟨_,same,rfl⟩
    | none =>
      simp only [step,bindParameter,get] at hit
      cases Except.ok.inj hit
      have len := drop_size (h n t List.mem_cons_self get)
      refine ⟨names.erase n,?_,by simp only [List.length_cons]; omega⟩
      intro k u found absent
      by_cases eq : k = n
      · subst k; simp at absent
      simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at absent
      exact Std.HashSet.mem_erase.mpr ⟨beq_eq_false_iff_ne.mpr (Ne.symm eq),same _ _ found absent⟩

theorem cost_reserved (ready : Reserved bs es names) :
    spent bs es ≤ mass es + requests es * (bs.length + names.size) := by
  induction es generalizing bs names with
  | nil => simp [spent]
  | cons e es ih =>
    let limit := bs.length + names.size
    have cost : charge bs e ≤ debit e + binds e * limit := Nat.le_trans (charged bs e)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _)
    change spent bs _ ≤ debit e + mass es + (binds e + requests es)*limit
    rw [spent,Nat.add_mul]
    cases had : step bs e with
    | error _ => simp only; omega
    | ok next =>
      obtain ⟨names',covered,eq⟩ := advance ready had
      have estimate := ih covered
      rw [eq] at estimate
      change spent next es ≤ mass es + requests es * limit at estimate
      simp only
      omega

theorem length_reserved (ready : Reserved bs es names) (ok : read bs es = .ok out) :
    out.length ≤ bs.length + names.size := by
  induction es generalizing bs names with
  | nil => cases Except.ok.inj ok; exact Nat.le_add_right _ _
  | cons e es ih =>
    rw [read_cons] at ok
    cases had : step bs e <;> rw [had] at ok <;> try contradiction
    obtain ⟨_,covered,eq⟩ := advance ready had
    rw [←eq]
    exact ih covered ok

def Pattern (observed expected : List Event) :=
  ∀ n t, Event.parameter n t ∈ observed → Event.parameter n (.var n) ∈ expected

private theorem patterns : (∀ p t, Pattern (trace p t) (trace p p)) ∧
    (∀ ps ts, Pattern (traces ps ts) (traces ps ps)) := by
  apply trace.mutual_induct
  all_goals intros
  all_goals simp_all [Pattern,trace,traces]
  all_goals try assumption
  all_goals intros
  all_goals try (apply_assumption <;> assumption)
  rename_i first rest n t h
  exact h.imp (first _ _) (rest _ _)

def distinct (seed : Env) (p : Ty) := (missing seed (trace p p)).size
def distinctMany (seed : Env) (ps : List Ty) := (missing seed (traces ps ps)).size

theorem pattern_reserved (matched : Pattern seen all) : Reserved seed seen (missing seed all) :=
  fun _ _ mem => reserves seed all _ _ (matched _ _ mem)

theorem work_distinct (seed : Env) (p t : Ty) :
    spent seed (trace p t) ≤ volume p + volume t + variables p * (seed.length + distinct seed p) := by
  have cost := cost_reserved (bs := seed) (pattern_reserved (patterns.1 p t))
  obtain ⟨size,count⟩ := capacity.1 p t
  exact Nat.le_trans cost (Nat.add_le_add size (Nat.mul_le_mul_right _ count))

theorem many_distinct (seed : Env) (ps ts : List Ty) :
    spent seed (traces ps ts) ≤ volumes ps + volumes ts + variablesMany ps * (seed.length + distinctMany seed ps) := by
  have cost := cost_reserved (bs := seed) (pattern_reserved (patterns.2 ps ts))
  obtain ⟨size,count⟩ := capacity.2 ps ts
  exact Nat.le_trans cost (Nat.add_le_add size (Nat.mul_le_mul_right _ count))

/-- Applies to every intermediate environment, including the one
    presented to the first conflicting parameter. -/
theorem workspace_distinct (prefix_ : pref <+: trace p t) (ok : read seed pref = .ok out) :
    out.length ≤ seed.length + distinct seed p :=
  length_reserved (fun n v mem => pattern_reserved (patterns.1 p t) n v (prefix_.subset mem)) ok

theorem workspace_many (prefix_ : pref <+: traces ps ts) (ok : read seed pref = .ok out) :
    out.length ≤ seed.length + distinctMany seed ps :=
  length_reserved (fun n v mem => pattern_reserved (patterns.2 ps ts) n v (prefix_.subset mem)) ok

/-- Choose the tighter lookup budget for the supplied seed and the
    number of distinct unbound names in the formal type. -/
def budget (initial occurrences unbound : Nat) :=
  occurrences * initial + min (triangular occurrences) (occurrences * unbound)

theorem bounded (seed : Env) (p t : Ty) :
    spent seed (trace p t) ≤ volume p + volume t + budget seed.length (variables p) (distinct seed p) := by
  have upper := work seed p t
  have shared := work_distinct seed p t
  rw [Nat.mul_add] at shared
  unfold search at upper
  unfold budget
  omega

theorem bounded_many (seed : Env) (ps ts : List Ty) :
    spent seed (traces ps ts) ≤ volumes ps + volumes ts + budget seed.length (variablesMany ps) (distinctMany seed ps) := by
  have upper := work_many seed ps ts
  have shared := many_distinct seed ps ts
  rw [Nat.mul_add] at shared
  unfold search at upper
  unfold budget
  omega

end ViveProofs.Cost.Generics
