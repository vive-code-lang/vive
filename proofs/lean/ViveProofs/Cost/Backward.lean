-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Backward
import Vive.Analysis.Worklist
import ViveProofs.Cost.Bits.Order
import ViveProofs.Cost.Links

/-! A backward union analysis starts with the empty table. Each frontier
    contains every site whose stored value might differ from its transfer.
    A strict update pays for its rescheduled dependents by acquiring one
    or more bits. The number of bits at the final fixed point determines
    an instance-specific work bound. -/
namespace ViveProofs.Cost.Backward

open Vive.Analysis (Links)
open Vive.Analysis.Links (transpose)
open Vive.Analysis.Backward
open Bits (Inside Subset)
open Worklist (total)

abbrev Table := Array Nat
abbrev Reads := Nat → List Nat

/-- The transfer uses only its declared inputs, preserves inclusion
    between those inputs, and returns a set of bounded width. -/
structure Rules (n width : Nat) (reads : Reads) (f : Transfer) : Prop where
  indices : ∀ i < n, ∀ j ∈ reads i, j < n
  bounded : ∀ i < n, ∀ a : Table, (∀ j ∈ reads i, Inside width a[j]!) → Inside width (f i a)
  mono : ∀ i < n, ∀ a b : Table, (∀ j ∈ reads i, Subset a[j]! b[j]!) → Subset (f i a) (f i b)

section

variable {n width : Nat} {reads : Reads} {f : Transfer} {a b : Table}

def Included (n : Nat) (a b : Table) := ∀ i < n, Subset a[i]! b[i]!

def Valid (n width : Nat) (a : Table) := a.size = n ∧ ∀ i < n, Inside width a[i]!

def Closed (n : Nat) (f : Transfer) (a : Table) := a.size = n ∧ ∀ i < n, Subset (f i a) a[i]!

structure Least (n width : Nat) (f : Transfer) (a : Table) : Prop where
  valid : Valid n width a
  fixed : ∀ i < n, a[i]! = f i a
  least : ∀ b, Closed n f b → Included n a b

/-- All stored sets lie below their current transfer, and equality holds
    at sites whose changes have been propagated. -/
structure Progress (n width : Nat) (f : Transfer) (a : Table) (pending : List Nat) : Prop where
  valid : Valid n width a
  ready : ∀ i ∈ pending, i < n
  lower : ∀ i < n, Subset a[i]! (f i a)
  quiet : ∀ i < n, i ∉ pending → a[i]! = f i a
  least : ∀ b, Closed n f b → Included n a b

private theorem frontier_perm (preds : Links) : (frontier n preds).Perm (List.range n) := by
  simp only [frontier,List.partition_eq_filter_filter]
  exact ((List.reverse_perm _).append_left _).trans (List.filter_append_perm _ _)

private theorem initial (all : todo.Perm (List.range n)) : Progress n width f (Array.replicate n 0) todo := by
  have zero (i : Nat) (hi : i < n) : (Array.replicate n 0)[i]! = 0 := by
    simp [getElem!_def,Array.getElem?_replicate,hi]
  have mem (i : Nat) : i ∈ todo ↔ i < n := all.mem_iff.trans List.mem_range
  exact ⟨⟨by simp,fun i hi => (zero i hi).symm ▸ Bits.zero _⟩,fun i => (mem i).mp,
    fun i hi => by rw [zero i hi]; exact Bits.empty _,fun i hi missing => (missing ((mem i).mpr hi)).elim,
    fun _ _ i hi => by rw [zero i hi]; exact Bits.empty _⟩

theorem put (a : Table) (pc x : Nat) (hi : pc < a.size) : (a.set! pc x)[pc]! = x := by
  simp [getElem!_def,Array.set!,hi]

theorem other (a : Table) (pc i x : Nat) (diff : i ≠ pc) : (a.set! pc x)[i]! = a[i]! := by
  simp [getElem!_def,Array.set!,Array.getElem?_setIfInBounds,Ne.symm diff]

private theorem Rules.monotone (r : Rules n width reads f) (hi : i < n) (le : Included n a b) :
    Subset (f i a) (f i b) := r.mono i hi a b fun j h => le j (r.indices i hi j h)

private theorem Rules.same (r : Rules n width reads f) (hi : i < n) (agree : ∀ j ∈ reads i, a[j]! = b[j]!) :
    f i a = f i b := by
  apply Subset.eq
  · apply r.mono i hi
    intro j hj; rw [agree j hj]; exact Subset.refl _
  · apply r.mono i hi
    intro j hj; rw [agree j hj]; exact Subset.refl _

variable {pc : Nat} {rest : List Nat}

private theorem Progress.skip (h : Progress n width f a (pc :: rest)) (eq : f pc a = a[pc]!) :
    Progress n width f a rest := by
  refine ⟨h.valid,(List.forall_mem_cons.mp h.ready).2,h.lower,?_,h.least⟩
  intro i hi miss
  by_cases same : i = pc
  · subst i; exact eq.symm
  exact h.quiet i hi (by simp [same,miss])

private theorem dependents (inRange : pc < n) :
    i ∈ (transpose n reads)[pc]! ↔ i < n ∧ pc ∈ reads i := by
  obtain ⟨size,_,rev⟩ := Links.transpose_spec n reads
  have h : pc < (transpose n reads).size := by omega
  simpa [inRange,getElem!_pos (transpose n reads) pc h,Links.neighbors_eq _ _ h] using rev pc i

private theorem Progress.grow (h : Progress n width f a (pc :: rest)) (r : Rules n width reads f) :
    Progress n width f (a.set! pc (f pc a)) ((transpose n reads)[pc]! ++ rest) := by
  let next := a.set! pc (f pc a)
  obtain ⟨at_,ready⟩ := List.forall_mem_cons.mp h.ready
  have pc_in : pc < a.size := h.valid.1.symm ▸ at_
  have written : next[pc]! = f pc a := put a _ _ pc_in
  have kept (i : Nat) (diff : i ≠ pc) : next[i]! = a[i]! := other _ _ _ _ diff
  have sub : Included n a next := by
    intro i hi
    by_cases same : i = pc
    · subst i; rw [written]; exact h.lower pc at_
    rw [kept i same]; exact Subset.refl _
  change Progress n width f next _
  refine ⟨⟨by simp [next,h.valid.1],?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    by_cases same : i = pc
    · subst i; rw [written]
      exact r.bounded pc hi _ (fun j hj => h.valid.2 j (r.indices _ hi j hj))
    rw [kept i same]; exact h.valid.2 i hi
  · exact List.forall_mem_append.mpr ⟨fun _ hit => ((dependents at_).mp hit).1,ready⟩
  · intro i hi
    have inc := r.monotone hi sub
    by_cases same : i = pc
    · subst i; rw [written]; exact inc
    rw [kept i same]; exact (h.lower i hi).trans inc
  · intro i hi miss
    have free : pc ∉ reads i := fun read => miss (List.mem_append_left _ ((dependents at_).mpr ⟨hi,read⟩))
    have noChange := r.same (a := next) (b := a) hi (fun j read => kept j (fun eq => free (eq ▸ read)))
    rw [noChange]
    by_cases same : i = pc
    · subst i; exact written
    rw [kept i same]
    exact h.quiet i hi fun mem => miss (List.mem_append_right _ ((List.mem_cons.mp mem).resolve_left same))
  · intro b upper i hi
    have old := h.least b upper
    by_cases same : i = pc
    · subst i; rw [written]; exact (r.monotone hi old).trans (upper.2 _ hi)
    rw [kept i same]; exact old i hi

end

abbrev Visit := Vive.Analysis.Worklist.Front Nat Table

/-- Each visit performs one transfer. The changed case prepends the
    exact list of dependents, with repeated occurrences intact. -/
inductive Run (ps : Links) (f : Transfer) : List Nat → Table → List Visit → Table → Prop where
  | done : Run ps f [] a [] a
  | skip (eq : f pc a = a[pc]!) (tail : Run ps f rest a xs out) :
      Run ps f (pc::rest) a (⟨pc,rest,a⟩::xs) out
  | grow (ne : f pc a ≠ a[pc]!) (tail : Run ps f (ps[pc]! ++ rest) (a.set! pc (f pc a)) xs out) :
      Run ps f (pc::rest) a (⟨pc,rest,a⟩::xs) out

variable {n width : Nat} {reads : Reads} {f : Transfer} {a b : Table}
variable {pc : Nat} {rest : List Nat}

private theorem size_set (a : Table) (pc v : Nat) : (a.set! pc v).size = a.size := by simp

theorem Run.result (h : Run ps f todo a xs out) : walk f ps todo a = out := by
  induction h with
  | done => rw [walk]
  | skip eq _ ih => rw [walk]; simp [eq,ih]
  | grow ne _ ih => rw [walk]; simpa [ne] using ih

def revisions (f : Transfer) (xs : List Visit) :=
  xs.filterMap fun v => if f v.input v.state == v.state[v.input]! then none else some v.input

def degree (ps : Links) (pc : Nat) := ps[pc]!.length
def growth (ps : Links) (pc : Nat) := degree ps pc - 1

/-- The first visit to each site is in the initial frontier. All
    subsequent visits arise from updates to a declared dependency. -/
theorem Run.counts (run : Run ps f todo a xs out) :
    xs.length = todo.length + Worklist.weight (degree ps) (revisions f xs) ∧
    ∀ v ∈ xs, v.rest.length+1 ≤ todo.length + Worklist.weight (growth ps) (revisions f xs) := by
  induction run with
  | done => simp [revisions]
  | skip eq _ ih =>
    simp only [revisions,List.length_cons,List.filterMap_cons,eq,beq_self_eq_true,if_true,
      List.forall_mem_cons] at ih ⊢
    exact ⟨by omega,by omega,fun v hv => by have := ih.2 v hv; omega⟩
  | grow ne _ ih =>
    simp only [revisions,List.length_cons,List.filterMap_cons,beq_iff_eq,if_neg ne,
      List.forall_mem_cons,Worklist.weight_cons,List.length_append,degree,growth] at ih ⊢
    exact ⟨by omega,by omega,fun v hv => by have := ih.2 v hv; omega⟩

/-- Charge each stored bit at its site's price. -/
def stored (width : Nat) (a : Table) (price : Nat → Nat) :=
  total a.size fun pc => Bits.count width a[pc]! * price pc

theorem stored_bound (width : Nat) (a : Table) (price : Nat → Nat) :
    stored width a price ≤ width * total a.size price := by
  rw [←Worklist.total_scale]
  exact Worklist.total_le (fun pc _ => Nat.mul_le_mul_right (price pc) (Bits.count_le width _))

private theorem Progress.price (h : Progress n width f a (pc :: rest)) (r : Rules n width reads f)
    (ne : f pc a ≠ a[pc]!) (price : Nat → Nat) :
    stored width a price + price pc ≤ stored width (a.set! pc (f pc a)) price := by
  have hi := h.ready pc List.mem_cons_self
  have pcIn : pc < a.size := h.valid.1.symm ▸ hi
  let count (a : Table) (j : Nat) := Bits.count width a[j]! * price j
  have cell := Worklist.total_cell (f := count a) (g := count (a.set! pc (f pc a))) pcIn
    (fun j _ diff => by simp only [count,other _ _ _ _ diff])
  simp only [count,put _ _ _ pcIn] at cell
  have bound := r.bounded pc hi a (fun j hj => h.valid.2 j (r.indices _ hi j hj))
  have extra := Nat.mul_le_mul_right (price pc) (Bits.count_strict bound (h.lower pc hi) (Ne.symm ne))
  rw [Nat.succ_mul] at extra
  simp only [stored,size_set]
  omega

private def remaining (ps : Links) (width : Nat) (a : Table) (todo : List Nat) :=
  todo.length + (width * total a.size (degree ps) - stored width a (degree ps))

private theorem Progress.less (h : Progress n width f a (pc :: rest)) (r : Rules n width reads f)
    (ne : f pc a ≠ a[pc]!) (ps : Links) :
    remaining ps width (a.set! pc (f pc a)) (ps[pc]! ++ rest) < remaining ps width a (pc :: rest) := by
  have cost := h.price r ne (degree ps)
  have end_ := stored_bound width (a.set! pc (f pc a)) (degree ps)
  simp only [degree,remaining,List.length_append,List.length_cons,size_set] at cost end_ ⊢
  omega

private theorem finish {todo : List Nat} {a : Table} (r : Rules n width reads f) (h : Progress n width f a todo) :
    ∃ xs out, Run (transpose n reads) f todo a xs out := by
  cases todo with
  | nil => exact ⟨[],_,.done⟩
  | cons pc rest =>
    by_cases eq : f pc a = a[pc]!
    · obtain ⟨xs,out,path⟩ := finish r (h.skip eq)
      exact ⟨_,out,.skip eq path⟩
    obtain ⟨xs,out,path⟩ := finish r (h.grow r)
    exact ⟨_,out,.grow eq path⟩
termination_by remaining (transpose n reads) width a todo
decreasing_by
  all_goals subst todo
  · simp [remaining]
  · exact h.less r eq _

private theorem Run.account (run : Run ps f todo a xs out) (r : Rules n width reads f) (eq : ps = transpose n reads)
    (start : Progress n width f a todo) :
    Least n width f out ∧ (∀ v ∈ xs, Progress n width f v.state (v.input :: v.rest)) ∧
      ∀ price, stored width a price + Worklist.weight price (revisions f xs) ≤ stored width out price := by
  subst ps
  induction run with
  | done =>
    exact ⟨⟨start.valid,by simpa using start.quiet,start.least⟩,by simp,by simp [revisions]⟩
  | skip eq _ ih =>
    obtain ⟨fixed,fronts,prices⟩ := ih (start.skip eq)
    exact ⟨fixed,List.forall_mem_cons.mpr ⟨start,fronts⟩,by simpa [revisions,eq] using prices⟩
  | grow ne _ ih =>
    obtain ⟨fixed,fronts,prices⟩ := ih (start.grow r)
    refine ⟨fixed,List.forall_mem_cons.mpr ⟨start,fronts⟩,fun price => ?_⟩
    have inc := start.price r ne price
    have finish := prices price
    simp only [revisions,List.filterMap_cons,beq_iff_eq,if_neg ne,Worklist.weight_cons] at *
    omega

/-- A finite execution of the actual dependency scheduler. The charge
    inequality holds for any per-site cost, in particular fanout. -/
structure Certificate (n width : Nat) (reads : Reads) (f : Transfer) (xs : List Visit) : Prop where
  trace : Run (transpose n reads) f (frontier n (transpose n reads)) (Array.replicate n 0) xs (solve n reads f)
  least : Least n width f (solve n reads f)
  fronts : ∀ v ∈ xs, Progress n width f v.state (v.input :: v.rest)
  charged : ∀ price, Worklist.weight price (revisions f xs) ≤ stored width (solve n reads f) price

theorem solved (r : Rules n width reads f) : ∃ xs, Certificate n width reads f xs := by
  have start := initial (width := width) (f := f) (frontier_perm (n := n) (transpose n reads))
  obtain ⟨xs,out,run⟩ := finish r start
  have eq : solve n reads f = out := run.result
  subst out
  obtain ⟨least,fronts,charge⟩ := run.account r rfl start
  exact ⟨xs,run,least,fronts,fun price => by have := charge price; omega⟩

theorem fixed_point (r : Rules n width reads f) : Least n width f (solve n reads f) :=
  (solved r).choose_spec.least

/-- Starting with the same sites in any order yields exactly the same table. -/
theorem order_independent (r : Rules n width reads f) (all : todo.Perm (List.range n)) :
    walk f (transpose n reads) todo (Array.replicate n 0) = solve n reads f := by
  obtain ⟨xs,out,run⟩ := finish r (initial all)
  rw [run.result]
  have left := (run.account r rfl (initial all)).1
  have right := fixed_point r
  have closed (t : Table) (h : Least n width f t) : Closed n f t :=
    ⟨h.valid.1,fun i hi => (h.fixed i hi) ▸ Subset.refl _⟩
  apply Array.ext (left.valid.1.trans right.valid.1.symm)
  intro i hi hj
  have lt : i < n := Nat.lt_of_lt_of_eq hi left.valid.1
  simpa only [getElem!_pos out i hi,getElem!_pos (solve n reads f) i hj] using
    Subset.eq (left.least _ (closed _ right) i lt) (right.least _ (closed _ left) i lt)

def edges (n : Nat) (reads : Reads) := total n fun i => (reads i).length

private theorem degree_bound (n : Nat) (reads : Reads) :
    total n (degree (transpose n reads)) ≤ edges n reads := by
  obtain ⟨size,bound,_⟩ := Links.transpose_spec n reads
  unfold Links.edges at bound
  rw [size] at bound
  refine Nat.le_trans (Worklist.total_le (g := fun i => ((transpose n reads).neighbors i).length) ?_) bound
  intro i hi
  have valid : i < (transpose n reads).size := by omega
  simp [degree,valid,getElem!_pos (transpose n reads) i valid]

theorem Certificate.charge (c : Certificate n width reads f xs) (price : Nat → Nat) :
    Worklist.weight price (revisions f xs) ≤ width * total n price := by
  have bound := stored_bound width (solve n reads f) price
  rw [c.least.valid.1] at bound
  exact Nat.le_trans (c.charged price) bound

/-- The last table gives a finer bound when few values are live. -/
theorem Certificate.transfers (c : Certificate n width reads f xs) :
    xs.length ≤ n + stored width (solve n reads f) (degree (transpose n reads)) := by
  have cost := c.trace.counts.1
  have bound := c.charged (degree (transpose n reads))
  simp only [(frontier_perm _).length_eq,List.length_range] at cost
  omega

/-- Each dependency can reschedule its reader at most once per bit. -/
theorem Certificate.bound (c : Certificate n width reads f xs) :
    xs.length ≤ n + width * edges n reads ∧ (revisions f xs).length ≤ width * n ∧
    ∀ v ∈ xs, v.rest.length+1 ≤ n + width * total n (growth (transpose n reads)) := by
  obtain ⟨eq,cost⟩ := c.trace.counts
  have time := c.charge (degree (transpose n reads))
  have space := c.charge (growth (transpose n reads))
  have graph := Nat.mul_le_mul_left width (degree_bound n reads)
  simp only [(frontier_perm _).length_eq,List.length_range] at cost eq
  exact ⟨by omega,by simpa using c.charge (fun _ => 1),fun v hv => by have := cost v hv; omega⟩

private theorem Run.preserves (run : Run ps f todo a xs out) {p : Table → Prop} (start : p a)
    (fronts : ∀ v ∈ xs, v.input < n) (put_ : ∀ i < n, ∀ b, p b → p (b.set! i (f i b))) : p out := by
  induction run with
  | done => exact start
  | skip _ _ ih => exact ih start (List.forall_mem_cons.mp fronts).2
  | grow _ _ ih =>
    obtain ⟨hi,rest⟩ := List.forall_mem_cons.mp fronts
    exact ih (put_ _ hi _ start) rest

theorem Certificate.preserves (c : Certificate n width reads f xs) {p : Table → Prop}
    (start : p (Array.replicate n 0)) (put_ : ∀ i < n, ∀ b, p b → p (b.set! i (f i b))) :
    p (solve n reads f) :=
  c.trace.preserves start (fun v hv => (c.fronts v hv).ready _ List.mem_cons_self) put_

theorem Certificate.transfers_le (c : Certificate n width reads f xs)
    (cap : ∀ i < n, Bits.count width (solve n reads f)[i]! ≤ population) :
    xs.length ≤ n + population * edges n reads := by
  have budget := degree_bound n reads
  refine Nat.le_trans c.transfers (Nat.add_le_add_left ?_ _)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left population budget)
  rw [stored,c.least.valid.1,←Worklist.total_scale]
  exact Worklist.total_le (fun pc h => Nat.mul_le_mul_right _ (cap pc h))

end ViveProofs.Cost.Backward
