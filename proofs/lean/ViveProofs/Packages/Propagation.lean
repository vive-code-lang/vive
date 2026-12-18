-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import Vive.Compiler.Package.Propagation

/-! A package planner propagates facts over a finite graph of worker
    symbols. Prove termination from a decreasing rank, and characterize
    its result as the least assignment satisfying all edge obligations. -/
namespace ViveProofs.Packages.Propagation

open Vive.Compiler.Package (Propagation)
open Vive.Compiler.Package.Propagation (Table Work)

variable {α : Type} {f : Propagation α}

/-- The semantic meaning of one contribution. The order can identify
    differently ordered lists carrying the same set of obligations. -/
structure Domain (f : Propagation α) where
  le : α → α → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  accept : String → α → α
  mono : ∀ n {x y}, le x y → le (accept n x) (accept n y)
  unchanged : f.extend n x offer = none → le (accept n offer) x
  grows : f.extend n x offer = some y → le x y
  receives : f.extend n x offer = some y → le (accept n offer) y
  least : f.extend n x offer = some y → le x z → le (accept n offer) z → le y z

namespace Domain
variable (d : Domain f)

def Below (a b : String → α) := ∀ n, d.le (a n) (b n)

theorem Below.refl (a : String → α) : d.Below a a := fun n => d.refl (a n)
theorem Below.trans {d : Domain f} (h : d.Below a b) (k : d.Below b c) : d.Below a c :=
  fun n => d.trans (h n) (k n)

def Edges (v : String → α) (src : String) :=
  ∀ dst ∈ f.targets src, d.le (d.accept dst (f.offered v src)) (v dst)

def Closed (v : String → α) := ∀ n, d.Edges v n

/-- The result contains the initial facts and their consequences along
    each edge. Every other such assignment includes it pointwise. -/
structure Solution (start answer : String → α) : Prop where
  grows : d.Below start answer
  closed : d.Closed answer
  least : ∀ other, d.Below start other → d.Closed other → d.Below answer other

private theorem incoming_le {d : Domain f} (h : d.Below a b) (closed : d.Closed b)
    (site : t ∈ f.targets n) : d.le (d.accept t (f.offered a n)) (b t) := by
  apply d.trans (d.mono t ?_) (closed n t site)
  unfold Propagation.offered
  cases f.fixed n <;> first | exact h n | exact d.refl _

/-- A finite set of sites whose ranks can change. The rank of a site
    decreases when new information arrives within the supplied bound. -/
structure Bound (d : Domain f) where
  limit : String → α
  closed : d.Closed limit
  names : List String
  targets : ∀ n t, t ∈ f.targets n → t ∈ names
  rank : String → α → Nat
  decrease : f.extend n x offer = some y → d.le y (limit n) → rank n y < rank n x

def Bound.weight {d : Domain f} (b : Bound d) (table : Table α) :=
  (b.names.map fun n => b.rank n (f.read table n)).sum

theorem sum_lower {g h : ι → Nat} (point : n ∈ xs) (lower : g n < h n)
    (le : ∀ t, g t ≤ h t) : (List.map g xs).sum < (List.map h xs).sum := by
  have all (ys : List ι) : (ys.map g).sum ≤ (ys.map h).sum := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x xs ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (le x) ih
  induction xs with
  | nil => cases point
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp point with rfl | mem
    · exact Nat.add_lt_add_of_lt_of_le lower (all xs)
    · exact Nat.add_lt_add_of_le_of_lt (le x) (ih mem)

@[simp] private theorem read_here (f : Propagation α) (xs : Table α) :
    f.read (xs.insert n x) n = x := by simp [Propagation.read]

private theorem read_other (neq : name ≠ n) (xs : Table α) :
    f.read (xs.insert n x) name = f.read xs name := by
  simp [Propagation.read, Std.HashMap.getD_insert, Ne.symm neq]

private theorem Bound.insert_lt {d : Domain f} (b : Bound d) (xs : Table α)
    (nmem : n ∈ b.names) (lower : b.rank n y < b.rank n (f.read xs n)) :
    b.weight (xs.insert n y) < b.weight xs := by
  apply sum_lower nmem
  · simpa using lower
  · intro t
    by_cases same : t = n
    · subst t; simpa using Nat.le_of_lt lower
    · rw [read_other same]
      exact Nat.le_refl _

/-- A send satisfies all the listed demands. A sender left off the
    queue offers exactly the same contribution it offered before. -/
private structure Batch {d : Domain f} (b : Bound d) (value : α) (xs : List String)
    (start out : Work α) : Prop where
  grows : d.Below (f.read start.table) (f.read out.table)
  receives : ∀ n ∈ xs, d.le (d.accept n value) (f.read out.table n)
  least : ∀ other, d.Below (f.read start.table) other →
    (∀ n ∈ xs, d.le (d.accept n value) (other n)) → d.Below (f.read out.table) other
  quiet : ∀ n ∉ out.pending, n ∉ start.pending ∧
    f.offered (f.read out.table) n = f.offered (f.read start.table) n
  progress : d.Below (f.read out.table) b.limit → out = start ∨ b.weight out.table < b.weight start.table

private theorem Batch.same {d : Domain f} {b : Bound d}
    (h : ∀ n ∈ xs, d.le (d.accept n value) (f.read w.table n)) : Batch b value xs w w :=
  ⟨Below.refl _ _,h,fun _ le _ => le,fun _ miss => ⟨miss,rfl⟩,fun _ => .inl rfl⟩

private theorem Batch.cons {d : Domain f} {b : Bound d}
    (h : Batch b v [n] start mid) (k : Batch b v xs mid out) : Batch b v (n::xs) start out := by
  refine ⟨h.grows.trans k.grows,?_,?_,?_,?_⟩
  · rw [List.forall_mem_cons]
    exact ⟨d.trans (h.receives n (by simp)) (k.grows n), k.receives⟩
  · intro upper bound all
    rw [List.forall_mem_cons] at all
    exact k.least _ (h.least _ bound (by simpa using all.1)) all.2
  · intro name absent
    obtain ⟨miss,same⟩ := k.quiet name absent
    obtain ⟨prior,old⟩ := h.quiet name miss
    exact ⟨prior,same.trans old⟩
  · intro bound
    rcases k.progress bound with rfl | lt
    · exact h.progress bound
    rcases h.progress (k.grows.trans bound) with rfl | lt'
    · exact .inr lt
    · exact .inr (Nat.lt_trans lt lt')

private theorem Batch.update {d : Domain f} (b : Bound d) (w : Work α) (h : n ∈ b.names) :
    Batch b value [n] w (f.update value w n) := by
  unfold Propagation.update
  split
  · rename_i skip
    exact .same (by simpa using d.unchanged skip)
  · rename_i next added
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x
      by_cases eq : x = n
      · subst x; simpa using d.grows added
      · rw [read_other eq]; exact d.refl _
    · simpa using d.receives added
    · intro upper old offer x
      by_cases eq : x = n
      · subst x; simpa using d.least added (old n) (offer n (by simp))
      · rw [read_other eq]; exact old x
    · intro x quiet
      simp only [Propagation.offered]
      cases fixed : f.fixed n <;> simp [fixed] at quiet
      · exact ⟨quiet.2,by rw [read_other quiet.1]⟩
      · refine ⟨quiet,?_⟩
        by_cases eq : x = n
        · subst x; simp [fixed]
        · rw [read_other eq]
    · intro bound
      exact .inr (b.insert_lt _ h (b.decrease added (by simpa using bound n)))

private theorem Batch.send {d : Domain f} (b : Bound d) (w : Work α) :
    Batch b (f.offered (f.read w.table) n) (f.targets n) w (f.send n w) := by
  have collect (xs : List String) (u : Work α) (v : α) (mem : ∀ x ∈ xs, x ∈ b.names) :
      Batch b v xs u (xs.foldl (f.update v) u) := by
    induction xs generalizing u with
    | nil => exact .same (by simp)
    | cons x xs ih =>
      rw [List.forall_mem_cons] at mem
      exact (Batch.update b _ mem.1).cons (ih _ mem.2)
  exact collect _ _ _ (b.targets n)

/-- Every sender left off the queue has already had its obligations met. -/
def Ready (table : Table α) (pending : List String) :=
  ∀ n ∉ pending, d.Edges (f.read table) n

private theorem ready_send {d : Domain f} (b : Bound d) (h : d.Ready xs (name :: rest)) :
    let w := f.send name ⟨xs,rest⟩
    d.Ready w.table w.pending := by
  have batch := Batch.send (n := name) b ⟨xs,rest⟩
  intro w n quiet t edge
  obtain ⟨missing,value⟩ := batch.quiet n quiet
  rw [value]
  by_cases eq : n = name
  · subst n; exact batch.receives t edge
  · exact d.trans (h n (by simpa [eq] using missing) t edge) (batch.grows t)

/-- Another worklist can specialize an update on reachable states.
    Each matching step lowers the total rank or shortens the queue. -/
theorem solveWith {d : Domain f} (b : Bound d) (g : Propagation α) (ok : Work α → Prop)
    (step : ∀ n xs ns, ok ⟨xs,n :: ns⟩ →
      g.send n ⟨xs,ns⟩ = f.send n ⟨xs,ns⟩ ∧ ok (f.send n ⟨xs,ns⟩))
    (xs : Table α) (pending : List String) (init : ok ⟨xs,pending⟩)
    (bounded : d.Below (f.read xs) b.limit) (ready : d.Ready xs pending) :
    d.Solution (f.read xs) (f.read (g.solve xs pending)) := by
  cases hp : pending with
  | nil =>
    rw [Propagation.solve]
    exact ⟨Below.refl _ _,fun n => ready n (by simp [hp]),fun _ h _ => h⟩
  | cons n ns =>
    let w := f.send n ⟨xs,ns⟩
    have batch := Batch.send (n := n) b ⟨xs,ns⟩
    have within : d.Below (f.read w.table) b.limit :=
      batch.least _ bounded (fun _ edge => incoming_le bounded b.closed edge)
    have progress := batch.progress within
    obtain ⟨eq,valid⟩ := step n xs ns (hp ▸ init)
    have answer := solveWith b g ok step w.table w.pending valid within (ready_send b (hp ▸ ready))
    rw [Propagation.solve,eq]
    exact ⟨batch.grows.trans answer.grows,answer.closed,fun y h k =>
      answer.least y (batch.least _ h (fun _ edge => incoming_le h k edge)) k⟩
termination_by (b.weight xs,pending.length)
decreasing_by
  change w = ⟨xs,ns⟩ ∨ b.weight w.table < b.weight xs at progress
  rcases progress with same | lt
  · dsimp only [w] at same
    rw [same,hp]
    exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ lt

/-- The worklist computes the least closed extension. -/
theorem solve {d : Domain f} (b : Bound d) (xs : Table α) (pending : List String)
    (bounded : d.Below (f.read xs) b.limit) (ready : d.Ready xs pending) :
    d.Solution (f.read xs) (f.read (f.solve xs pending)) :=
  solveWith b f (fun _ => True) (fun _ _ _ _ => ⟨rfl, trivial⟩) xs pending trivial bounded ready

end Domain
end ViveProofs.Packages.Propagation
