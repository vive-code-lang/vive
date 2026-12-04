-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceState
import Std.Data.HashMap.Lemmas

/-! The sparse tables store multiplicities at slot numbers and
    physical address prefixes. Zero is represented by absence. -/
namespace Vive.Core.Check.PlaceLoans

inductive Region where
  | slot (exclusive : Bool)
  | home | subtree

def table (loans : PlaceLoans) : Region → Std.HashMap Nat Nat
  | .slot false => loans.roots
  | .slot true => loans.mutableRoots
  | .home => loans.homes
  | .subtree => loans.subtrees

def labels (ps : Option Places) (slot : Slot) (mode : Region) (p : Nat) : List Nat :=
  match mode with
  | .slot false => [p]
  | .slot true => if slot.ty.isExclusiveView then [p] else []
  | .home => ps.elim [] (fun s => [s.label p])
  | .subtree => ps.elim [] (fun s => s.path p)

theorem change_table (loans : PlaceLoans) (places : Option Places) (slot : Slot) (parent : Nat) (add : Bool) (ex : Region) :
    (loans.change places slot parent add).table ex = adjustAll (loans.table ex) (labels places slot ex parent) add := by
  cases places <;> cases ex <;> try rfl
  all_goals rename_i flag; cases flag <;> try rfl
  all_goals simp only [change,table,labels]; split <;> rfl

def stored (n : Nat) := if n = 0 then none else some n

theorem getD_stored (n : Nat) : (stored n).getD 0 = n := by cases n <;> rfl

private def inc (n amount : Nat) (add : Bool) := if add then n+amount else n-amount

private theorem adjust_count {m : Std.HashMap Nat Nat} (found : m[key]? = stored n) :
    (adjust m parent add)[key]? = stored (inc n (if parent = key then 1 else 0) add) := by
  unfold adjust
  by_cases same : parent = key
  · subst parent
    simp only [Std.HashMap.getD_eq_getD_getElem?,found,getD_stored,if_true]
    cases add
    · by_cases last : n ≤ 1
      · simp [last,inc,stored,Nat.sub_eq_zero_of_le last]
      · simp [last,inc,stored,show n-1 ≠ 0 by omega]
    · simp [inc,stored]
  simp only [if_neg same]
  split
  · simp [Std.HashMap.getElem?_insert,same,found,inc]
  split
  · simp [Std.HashMap.getElem?_erase,same,found,inc]
  simp [Std.HashMap.getElem?_insert,same,found,inc]

def changeMany (loans : PlaceLoans) (places : Option Places) (slot : Slot) (parents : List Nat) (add : Bool) :=
  parents.foldl (fun t p => t.change places slot p add) loans

private theorem adjusted (keys : List Nat) (seen : m[key]? = stored n) :
    (adjustAll m keys add)[key]? = stored (inc n (keys.count key) add) := by
  induction keys generalizing m n with
  | nil => simpa [inc,adjustAll] using seen
  | cons p ps ih =>
    change (adjustAll (adjust m p add) ps add)[key]? = _
    rw [ih (adjust_count seen)]
    by_cases same : p = key <;> cases add <;> simp [inc,same,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,Nat.sub_sub]

def weight (places : Option Places) (slot : Slot) (parents : List Nat) (ex : Region) (key : Nat) :=
  (parents.flatMap (labels places slot ex)).count key

theorem weight_cons : weight places s (p::ps) ex key = (labels places s ex p).count key + weight places s ps ex key := by
  simp [weight]

theorem many_count (parents : List Nat) (found : (loans.table ex)[key]? = stored n) :
    ((changeMany loans places slot parents add).table ex)[key]? =
      stored (if add then n+weight places slot parents ex key else n-weight places slot parents ex key) := by
  change _ = stored (inc n (weight places slot parents ex key) add)
  induction parents generalizing n loans with
  | nil => simpa [changeMany,weight,inc] using found
  | cons p ps ih =>
    have next : ((loans.change places slot p add).table ex)[key]? = stored (inc n ((labels places slot ex p).count key) add) := by
      rw [change_table,adjusted _ found]
    change ((changeMany (loans.change places slot p add) places slot ps add).table ex)[key]? = _
    rw [ih next,weight_cons]
    cases add <;> simp [inc,Nat.add_assoc,Nat.sub_sub]

abbrev Contents := Nat → SlotState

def mass (places : Option Places) (slots : Array Slot) (read : Contents) (exclusive : Region) (key : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass places slots read exclusive key n + weight places slots[n]! (read n).parents exclusive key

variable {read next : Contents} {slots : Array Slot} {key i n : Nat}

theorem mass_eq (same : ∀ i < n, read i = next i) : mass places slots read ex key n = mass places slots next ex key n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mass,same n (by omega),ih (fun i h => same i (by omega))]

private theorem mass_le (h : i < n) : weight places slots[i]! (read i).parents ex key ≤ mass places slots read ex key n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [mass]
    by_cases done : i = n
    · subst i; omega
    have le := ih (by omega)
    omega

theorem mass_replace (bound : i < n) (same : ∀ j < n, j ≠ i → read j = next j) :
    mass places slots next ex key n = mass places slots read ex key n -
      weight places slots[i]! (read i).parents ex key + weight places slots[i]! (next i).parents ex key := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [mass,mass]
    by_cases last : i = n
    · subst i
      rw [mass_eq (read:=read) (next:=next) (fun j h => same j (by omega) (by omega))]
      omega
    have le := mass_le (places:=places) (slots:=slots) (read:=read) (ex:=ex) (key:=key) (show i<n by omega)
    rw [ih (by omega) (fun j h diff => same j (by omega) diff),same n (by omega) (Ne.symm last)]
    omega

private theorem weight_nonzero : weight places slot parents ex key ≠ 0 ↔ ∃ p ∈ parents, key ∈ labels places slot ex p := by
  simp [weight,List.count_eq_zero,List.mem_flatMap]

theorem mass_positive : mass places slots read ex key n ≠ 0 ↔ ∃ i < n, ∃ p ∈ (read i).parents, key ∈ labels places slots[i]! ex p := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass]
    constructor
    · intro positive
      by_cases earlier : mass places slots read ex key n = 0
      · exact ⟨n,by omega,weight_nonzero.mp (by omega)⟩
      obtain ⟨i,hi,ok⟩ := ih.mp earlier
      exact ⟨i,by omega,ok⟩
    · rintro ⟨i,hi,ok⟩
      have le := mass_le (places:=places) (slots:=slots) (read:=read) (ex:=ex) (key:=key) hi
      have not_ := weight_nonzero.mpr ok
      rw [mass] at le
      omega

def Counts (places : Option Places) (loans : PlaceLoans) (slots : Array Slot) (n : Nat) (read : Contents) :=
  ∀ ex key, (loans.table ex)[key]? = stored (mass places slots read ex key n)

theorem Counts.empty : Counts places {} slots 0 read := by
  intro ex key
  cases ex <;> simp [table,mass,stored]; rename_i b; cases b <;> simp

theorem Counts.add (h : Counts places loans slots n read) :
    Counts places (changeMany loans places slots[n]! (read n).parents true) slots (n+1) read :=
  fun ex key => many_count _ (h ex key)

theorem Counts.congr (h : Counts places loans slots n read) (same : ∀ i < n, read i = next i) : Counts places loans slots n next := by
  intro ex key
  rw [←mass_eq same]
  exact h ex key

theorem Counts.replace (h : Counts places loans slots n read) (bound : i < n) (same : ∀ j < n, j ≠ i → read j = next j) :
    Counts places (changeMany (changeMany loans places slots[i]! (read i).parents false) places slots[i]! (next i).parents true)
      slots n next := by
  intro ex key
  rw [mass_replace bound same]
  exact many_count _ (many_count _ (h ex key))

def Indexed (loans : PlaceLoans) (places : Option Places) (slots : Array Slot) (state : Array SlotState) := Counts places loans slots state.size (state[·]!)

theorem Indexed.member (h : Indexed loans places slots state) :
    (loans.table ex).contains key ↔ ∃ i < state.size, ∃ p ∈ state[i]!.parents, key ∈ labels places slots[i]! ex p := by
  rw [←mass_positive,Std.HashMap.contains_eq_isSome_getElem?,h]
  unfold stored
  split <;> simp_all

theorem Indexed.held (h : Indexed loans places slots state) :
    loans.roots.contains key ↔ ∃ i < state.size, key ∈ state[i]!.parents := by
  simpa [table,labels] using h.member (ex:=.slot false) (key:=key)

theorem Indexed.exclusive (h : Indexed loans places slots state) :
    loans.mutableRoots.contains key ↔ ∃ i < state.size, slots[i]!.ty.isExclusiveView ∧ key ∈ state[i]!.parents := by
  have property (v : Slot) (ps : List Nat) : (∃ p ∈ ps, key ∈ labels places v (.slot true) p) ↔
      v.ty.isExclusiveView ∧ key ∈ ps := by
    cases hit : v.ty.isExclusiveView <;> simp [labels,hit]
  simpa only [table,property] using h.member (ex:=.slot true) (key:=key)

theorem retained (s : SlotState) : s.retains key ↔ key ∈ s.parents := by
  cases s <;> simp [SlotState.retains,SlotState.parents]
  rename_i roots
  cases roots <;> simp [LoanOrigin.contains,LoanOrigin.roots,or_assoc]

/-- The cached lookup gives the same answer as the full scan. -/
theorem Indexed.scan (h : Indexed loans places slots state) : loans.roots.contains key = SlotState.hasLoan state key := by
  apply Bool.eq_iff_iff.mpr
  rw [h.held,SlotState.hasLoan,Array.any_eq_true]
  constructor
  · rintro ⟨i,hi,mem⟩
    rw [getElem!_pos state i hi] at mem
    exact ⟨i,hi,(retained _).mpr mem⟩
  · rintro ⟨i,hi,mem⟩
    exact ⟨i,hi,by rw [getElem!_pos state i hi]; exact (retained _).mp mem⟩

end Vive.Core.Check.PlaceLoans
