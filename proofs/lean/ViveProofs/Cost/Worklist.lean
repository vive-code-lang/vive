-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable

/-! Work and space in the indexed reachability traversal. The input to
    `Counted` is the `Scan` returned by the production reader on success.
    Count each hash membership query, each invocation of the transfer
    function, and the longest pending list, including its initial contents.
    Hashing, transfer bodies and the allocator have their own costs. -/
namespace ViveProofs.Cost.Worklist

open Vive.Analysis.Reachable

variable {α : Type}

/-- Sum a nonnegative weight over the occurrences in a list. -/
def weight (f : α → Nat) (xs : List α) := (xs.map f).sum

@[simp] theorem weight_nil (f : α → Nat) : weight f [] = 0 := rfl

@[simp] theorem weight_cons (f : α → Nat) (x : α) (xs : List α) :
    weight f (x :: xs) = f x + weight f xs := rfl

theorem weight_const (xs : List α) (n : Nat) : weight (fun _ => n) xs = xs.length * n := by
  simp [weight, List.map_const']

theorem weight_mono {xs : List α} {f g : α → Nat} (le : ∀ x ∈ xs, f x ≤ g x) : weight f xs ≤ weight g xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp le
    exact Nat.add_le_add first (ih rest)

@[simp] theorem weight_one (xs : List α) : weight (fun _ => 1) xs = xs.length := by
  simp [weight_const]

theorem weight_le (f : α → Nat) (xs : List α) (bound : ∀ x ∈ xs, f x ≤ n) :
    weight f xs ≤ xs.length * n := by
  rw [← weight_const xs n]
  exact weight_mono bound

theorem weight_append (f : α → Nat) (xs ys : List α) :
    weight f (xs ++ ys) = weight f xs + weight f ys := by
  induction xs <;> simp_all [Nat.add_assoc]

/-- Charge an array once at each in-range position. -/
def total (n : Nat) (f : Nat → Nat) := weight f (List.range n)

theorem total_congr {f g : Nat → Nat} (eq : ∀ i < n, f i = g i) : total n f = total n g := by
  unfold total weight
  rw [List.map_congr_left (l := List.range n) (fun i hi => eq i (List.mem_range.mp hi))]

private theorem total_next (f : Nat → Nat) (n : Nat) : total (n+1) f = total n f + f n := by
  simp [total,List.range_succ,weight_append]

theorem total_le {f g : Nat → Nat} (le : ∀ i < n, f i ≤ g i) : total n f ≤ total n g :=
  weight_mono (fun i hi => le i (List.mem_range.mp hi))

@[simp] theorem total_const (n cost : Nat) : total n (fun _ => cost) = n * cost := by
  simp [total, weight_const]

theorem total_scale (n k : Nat) (cost : Nat → Nat) : total n (fun i => k * cost i) = k * total n cost := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total_next,ih,Nat.mul_add]

theorem total_cell {f g : Nat → Nat} (hi : i < n) (other : ∀ j < n, j ≠ i → f j = g j) :
    total n f + g i = total n g + f i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [total_next,total_next]
    by_cases here : i = n
    · subst i
      rw [total_congr (n := n) (fun j hj => other j (by omega) (by omega))]
      omega
    have := other n (by omega) (Ne.symm here)
    have := ih (by omega) (fun j hj => other j (by omega))
    omega

@[simp] private theorem weight_reverse (f : α → Nat) (xs : List α) :
    weight f xs.reverse = weight f xs := by
  induction xs <;> simp_all [weight_append,Nat.add_comm]

section
variable [BEq α] [LawfulBEq α] {f : α → Nat} {xs ys : List α}

private theorem weight_erase (present : x ∈ xs) : f x + weight f (xs.erase x) = weight f xs := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    by_cases same : y = x
    · simp [same]
    have mem := (List.mem_cons.mp present).resolve_left (Ne.symm same)
    rw [List.erase_cons_tail (by simpa using same),weight_cons,weight_cons,← ih mem]
    omega

omit [BEq α] [LawfulBEq α] in
private theorem repeated_weight (f : α → Nat) (xs : List α) (n : Nat) :
    weight f (List.replicate n xs).flatten = n * weight f xs := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,weight_append,ih,Nat.succ_mul,Nat.add_comm]

/-- A supply of copies pays once per occurrence of each charged site. -/
private theorem multiplicity (enough : ∀ i, f i ≠ 0 → xs.count i ≤ ys.count i) :
    weight f xs ≤ weight f ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons i xs ih =>
    have sub : ∀ j, f j ≠ 0 → xs.count j ≤ (ys.erase i).count j := by
      intro j nz
      have h := enough j nz
      rw [List.count_cons] at h
      rw [List.count_erase]
      omega
    by_cases free : f i = 0
    · simp only [weight_cons,free,Nat.zero_add]
      exact ih (fun j nz => by have := enough j nz; rw [List.count_cons] at this; omega)
    have exists_ := enough i free
    rw [List.count_cons_self] at exists_
    have found : i ∈ ys := List.count_pos_iff.mp (by omega)
    rw [weight_cons,← weight_erase found]
    exact Nat.add_le_add_left (ih sub) _

theorem copies (k : Nat) (covered : ∀ i ∈ xs, f i ≠ 0 → i ∈ ys ∧ xs.count i ≤ k) :
    weight f xs ≤ k * weight f ys := by
  rw [← repeated_weight]
  apply multiplicity
  intro i nz
  by_cases hit : i ∈ xs
  · obtain ⟨mem,small⟩ := covered i hit nz
    have := Nat.mul_le_mul_left k (List.count_pos_iff.mpr mem)
    simp only [List.count_flatten,List.map_replicate,List.sum_replicate_nat]
    omega
  · simp [List.count_eq_zero.mpr hit]

/-- A traversal pays each fresh vertex's weight once. Vertices of zero
    weight (such as an out-of-range branch target with no edges) need
    no entry in the budget. -/
theorem within (once : xs.Nodup) (covered : ∀ x ∈ xs, f x ≠ 0 → x ∈ ys) :
    weight f xs ≤ weight f ys := by
  have single (i : α) : ∀ (xs : List α), xs.Nodup → xs.count i ≤ 1 := by
    intro xs once
    induction xs with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨miss,tail⟩ := List.nodup_cons.mp once
      by_cases eq : a = i
      · subst i; simp [List.count_eq_zero.mpr miss]
      simpa [List.count_cons,eq] using ih tail
  simpa using copies (f := f) 1 (fun i hi nz => ⟨covered i hi nz,single i xs once⟩)

end

/-- Repeated edges contribute once per occurrence in the transfer's output. -/
def degree (next : α → Except String (List α)) (x : α) :=
  ((next x).toOption.getD []).length

/-- Inserting `d` successors replaces the popped vertex. Only `d > 1`
    can grow the pending list. -/
def growth (next : α → Except String (List α)) (x : α) := degree next x - 1

structure Work where
  probes : Nat
  transfers : Nat
  peak : Nat

variable [BEq α] {next : α → Except String (List α)}

/-- The original scan derivation determines the counts. Both a repeated
    target and a fresh target cost one membership probe. -/
inductive Counted : {pending seen found : List α} → Scan next pending seen found → Work → Prop where
  | finish : Counted Scan.finish ⟨0,0,0⟩
  | skip {tail : Scan next pending seen found} (count : Counted tail w) :
      Counted (Scan.skip known tail) ⟨w.probes+1,w.transfers,max (pending.length+1) w.peak⟩
  | visit {tail : Scan next (children ++ pending) (x :: seen) found} (count : Counted tail w) :
      Counted (Scan.visit fresh called tail) ⟨w.probes+1,w.transfers+1,max (pending.length+1) w.peak⟩

theorem counted (run : Scan next pending seen found) : ∃ work, Counted run work := by
  induction run with
  | finish => exact ⟨_,.finish⟩
  | skip known _ ih =>
    obtain ⟨_,count⟩ := ih
    exact ⟨_,.skip (known := known) count⟩
  | visit fresh called _ ih =>
    obtain ⟨_,count⟩ := ih
    exact ⟨_,.visit (fresh := fresh) (called := called) count⟩

variable {pending seen found : List α} {run : Scan next pending seen found}

private theorem accounting (h : Counted run w) :
    w.transfers + seen.length = found.length ∧
    w.probes + weight (degree next) seen = pending.length + weight (degree next) found ∧
    w.transfers ≤ w.probes ∧
    weight (growth next) seen ≤ weight (growth next) found ∧
    w.peak + weight (growth next) seen ≤ pending.length + weight (growth next) found := by
  induction h with
  | finish => simp
  | skip _ ih => simp only [List.length_cons]; omega
  | @visit children pending x seen found w fresh called tail count ih =>
    have eq : degree next x = children.length := by simp [degree,called,Except.toOption]
    simp only [List.length_cons,List.length_append,weight_cons,growth,eq] at ih ⊢
    omega

variable [Hashable α] [LawfulBEq α]

/-- For any successful call, the total membership probes are exactly
    the number of roots plus the number of outgoing edges at reachable
    vertices. The transfer is called once per reachable vertex, even
    in graphs with cycles and duplicate roots. -/
theorem reader (ok : reachableFromRoots roots next = .ok found) :
    ∃ w, Counted (reachableFromRoots_scan ok) w ∧
      w.transfers = found.length ∧
      w.probes = roots.length + weight (degree next) found ∧
      w.transfers ≤ w.probes ∧
      w.peak ≤ roots.length + weight (growth next) found := by
  obtain ⟨w,count⟩ := counted (reachableFromRoots_scan ok)
  exact ⟨w,count,by simpa using accounting count⟩

/-- Instruction indices that have at least one successor lie among
    `sources`. An endpoint that produces no new work can be outside
    that list, as can an invalid instruction index. -/
def Supported (next : α → Except String (List α)) (sources : List α) :=
  ∀ x, degree next x ≠ 0 → x ∈ sources

/-- Total transfers with finite support terminate on every choice of roots. -/
theorem finite (total : ∀ x, ∃ ys, next x = .ok ys) (support : Supported next sources) :
    ∃ found, reachableFromRoots roots next = .ok found := by
  apply admits_iff_finite_solution.mpr
  let targets := sources.flatMap fun x => (next x).toOption.getD []
  refine ⟨roots ++ targets,fun x hx => List.mem_append_left _ hx,?_⟩
  intro x _
  obtain ⟨ys,ran⟩ := total x
  refine ⟨ys,ran,fun y hy => List.mem_append_right _ ?_⟩
  have pos := List.length_pos_of_mem hy
  have nz : degree next x ≠ 0 := by simpa [degree,ran,Except.toOption] using (Nat.ne_of_gt pos)
  exact List.mem_flatMap.mpr ⟨x,support x nz,by simpa [ran,Except.toOption] using hy⟩

/-- Bounds measured on the production traversal. In particular, the
    number of distinct results bounds the number of transfer invocations
    exactly, and cannot exceed the number of membership probes. -/
def Bounded (ok : reachableFromRoots roots next = .ok found) (probes peak : Nat) :=
  ∃ w, Counted (reachableFromRoots_scan ok) w ∧
    w.transfers = found.length ∧ w.transfers ≤ w.probes ∧
    w.probes ≤ probes ∧ w.peak ≤ peak

/-- Each of `n` possible sources produces at most `arity` successors.
    Probe cost grows by at most `arity` per source, and pending space
    grows by at most `arity-1` since one target is popped. -/
theorem bound (ok : reachableFromRoots roots next = .ok found)
    (support : Supported next sources) (size : ∀ x, degree next x ≤ arity) :
    Bounded ok (roots.length + sources.length * arity)
      (roots.length + sources.length * (arity - 1)) := by
  have once := (reachableFromRoots_exact ok).1
  obtain ⟨w,measured,transfers,probes,le,peak⟩ := reader ok
  have hd := within (ys := sources) once (fun x _ => support x)
  have hg : weight (growth next) found ≤ weight (growth next) sources :=
    within once (fun x _ more => support x (by unfold growth at more; omega))
  have ds := weight_le (degree next) sources (fun x _ => size x)
  have gs := weight_le (growth next) sources (fun x _ => Nat.sub_le_sub_right (size x) 1)
  exact ⟨w,measured,transfers,le,by omega,by omega⟩

end ViveProofs.Cost.Worklist
