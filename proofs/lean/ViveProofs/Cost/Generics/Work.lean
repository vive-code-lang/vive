-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Generics.Trace
import ViveProofs.Cost.Worklist
import ViveProofs.Cost.Generics.Equality

/-! Count matched type-constructor pairs, nominal argument cells read
    to check arity, and binding-list entries compared by name. Repeated
    parameters include the type equality work up to its first mismatch.
    The reader stops at its first conflict.
    String and numeric comparisons are individual operations. -/
namespace ViveProofs.Cost.Generics

open Vive.Core TypeBindings
open Worklist (weight weight_append)

def debit : Event → Nat
  | .inspect cells => 1 + cells
  | .parameter _ t => 1 + volume t

def binds : Event → Nat
  | .inspect _ => 0
  | .parameter .. => 1

abbrev mass := weight debit
abbrev requests := weight binds

/-- Count parameter occurrences even in children which this actual
    type need not match. -/
def variables (t : Ty) := requests (trace t t)
def variablesMany (ts : List Ty) := requests (traces ts ts)

@[simp] theorem sliceElement (t : Ty) : (Ty.slice t).sliceElement? = some t := rfl

private theorem element_volume (found : Ty.sliceElement? parent = some elem) : volume elem ≤ volume parent := by
  unfold Ty.sliceElement? at found
  split at found <;> cases found <;> simp [volume] <;> omega

theorem capacity :
    (∀ p t, mass (trace p t) ≤ volume p + volume t ∧ requests (trace p t) ≤ variables p) ∧
    (∀ ps ts, mass (traces ps ts) ≤ volumes ps + volumes ts ∧ requests (traces ps ts) ≤ variablesMany ps) := by
  apply trace.mutual_induct
  all_goals intros
  all_goals try have bound := element_volume (by assumption)
  all_goals simp_all [trace,traces,mass,requests,variables,variablesMany,debit,binds,weight_append,volume,volumes]
  all_goals first | omega | exact Nat.le_trans (positive _) (Nat.le_add_right _ _) | (split <;> simp_all <;> omega)

def probes (name : String) : Env → Nat
  | [] => 0
  | (key,_) :: rest => if name == key then 1 else 1 + probes name rest

theorem probes_le (n : String) (bs : Env) : probes n bs ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rcases p with ⟨key,_⟩
    simp only [probes,List.length_cons]
    split <;> omega

theorem probes_miss (missing : seed.lookup n = none) : probes n seed = seed.length := by
  induction seed with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k,t⟩
    by_cases eq : n = k
    · subst k; simp at missing
    · simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at missing
      simp [probes,eq,ih missing,Nat.add_comm]

theorem probes_eq (n : String) (bs : Env) :
    probes n bs = min bs.length ((bs.map Prod.fst).idxOf n + 1) := by
  induction bs with
  | nil => simp [probes]
  | cons p ps ih =>
    rcases p with ⟨k,t⟩
    by_cases eq : k = n
    · simp [probes,eq]
    · simp [probes,beq_eq_false_iff_ne.mpr eq,Ne.symm eq,List.idxOf_cons,ih]
      omega

def charge (bs : Env) : Event → Nat
  | .inspect cells => 1 + cells
  | .parameter n t => 1 + probes n bs + (bs.lookup n).elim 0 fun prev => (compareTypes prev t).2

theorem charged (bs : Env) (e : Event) : charge bs e ≤ debit e + binds e * bs.length := by
  cases e with
  | inspect _ => simp [charge,debit,binds]
  | parameter n t =>
    have size := probes_le n bs
    simp only [charge,debit,binds,Nat.one_mul]
    cases bs.lookup n with
    | none => simp only [Option.elim]; omega
    | some x =>
      have cost := (equality x t).2
      simp only [Option.elim]
      omega

/-- Charge the failing request and stop. -/
def spent (bs : Env) : List Event → Nat
  | [] => 0
  | e :: rest => charge bs e + match step bs e with
    | .ok next => spent next rest
    | .error _ => 0

private theorem added (ok : bindParameter seed n t = .ok out) : out.length ≤ seed.length + 1 := by
  unfold bindParameter at ok
  split at ok
  · split at ok <;> try contradiction
    cases Except.ok.inj ok
    omega
  · cases Except.ok.inj ok
    exact Nat.le_refl _

/-- Number of earlier occurrences examined if each lookup adds a
    previously unbound name, P(P−1)/2. -/
def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + n

theorem triangular_eq (n : Nat) : 2 * triangular n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [triangular,Nat.succ_mul,Nat.mul_succ]; omega

def search (entries params : Nat) := params * entries + triangular params

theorem growing (old fresh : Nat) (le : old ≤ fresh) (p : Nat) : search old p ≤ search fresh p :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _

private theorem advance (entries p : Nat) : search entries (p+1) = entries + search (entries+1) p := by
  simp only [search,triangular,Nat.succ_mul,Nat.mul_succ]
  omega

private theorem reserve (entries m n : Nat) (le : m ≤ n) : search entries m ≤ search entries n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases eq : m = n+1
    · simp [eq]
    refine Nat.le_trans (ih (by omega)) ?_
    simp only [search,triangular,Nat.succ_mul]
    omega

theorem spent_bound (es : List Event) (bs : Env) :
    spent bs es ≤ mass es + search bs.length (requests es) := by
  induction es generalizing bs with
  | nil => simp [spent]
  | cons e es ih =>
    cases e with
    | inspect cells =>
      have tail := ih bs
      simpa [spent,step,charge,debit,binds,Nat.add_assoc] using Nat.add_le_add_left tail (1+cells)
    | parameter n t =>
      have cost := charged bs (.parameter n t)
      simp only [debit,binds,Nat.one_mul] at cost
      have room := advance bs.length (requests es)
      change spent bs _ ≤ 1 + volume t + mass es + search bs.length (1 + requests es)
      rw [Nat.add_comm 1 (requests es),room,spent]
      cases h : step bs (.parameter n t) with
      | error _ => simp only; omega
      | ok next =>
        have len := added h
        have avail := growing _ _ len (requests es)
        have tail := ih next
        simp only
        omega

theorem length_bound (run : read seed es = .ok out) : out.length ≤ seed.length + requests es := by
  induction es generalizing seed with
  | nil => cases Except.ok.inj run; simp
  | cons e es ih =>
    cases e with
    | inspect _ => rw [read_check] at run; simpa [binds] using ih run
    | parameter n t =>
      rw [read_cons] at run
      cases s : step seed (.parameter n t) <;> rw [s] at run <;> try contradiction
      have len := added s
      have last := ih run
      change out.length ≤ seed.length + (1 + requests es)
      omega

/-- A bound for the whole check, including all later repetitions,
    valid on both recognition and conflict. -/
theorem work (seed : Env) (pattern actual : Ty) :
    spent seed (trace pattern actual) ≤ volume pattern + volume actual + search seed.length (variables pattern) := by
  obtain ⟨size,count⟩ := capacity.1 pattern actual
  exact Nat.le_trans (spent_bound _ seed) (Nat.add_le_add size (reserve _ _ _ count))

theorem work_many (seed : Env) (patterns actuals : List Ty) :
    spent seed (traces patterns actuals) ≤ volumes patterns + volumes actuals + search seed.length (variablesMany patterns) := by
  obtain ⟨size,count⟩ := capacity.2 patterns actuals
  exact Nat.le_trans (spent_bound _ seed) (Nat.add_le_add size (reserve _ _ _ count))

theorem workspace (hit : collect seed pattern actual = .ok out) : out.length ≤ seed.length + variables pattern :=
  Nat.le_trans (length_bound ((trace_eq _ _ _).trans hit)) (Nat.add_le_add_left (capacity.1 pattern actual).2 _)

end ViveProofs.Cost.Generics
