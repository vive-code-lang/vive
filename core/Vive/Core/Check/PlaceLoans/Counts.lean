-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceState
import Std.Data.HashMap.Lemmas

/-! Both loan indices store the multiplicity of a parent among the
    current descriptors. The mutable index counts only exclusive
    descriptors. Zero is represented by absence of the key. -/
namespace Vive.Core.Check.PlaceLoans

def table (loans : PlaceLoans) (exclusive : Bool) := if exclusive then loans.mutableRoots else loans.roots

def tracks (slot : Slot) (exclusive : Bool) := !exclusive || slot.ty.isExclusiveView

theorem change_table (loans : PlaceLoans) (places : Option Places) (slot : Slot) (parent : Nat) (add exclusive : Bool) :
    (loans.change places slot parent add).table exclusive =
      if tracks slot exclusive then adjust (loans.table exclusive) parent add else loans.table exclusive := by
  unfold PlaceLoans.change
  dsimp only
  cases places <;> simp only [pure,bind,Id.run] <;> first | (split <;> cases exclusive <;> rfl) | (cases exclusive <;> rfl)

def stored (n : Nat) := if n = 0 then none else some n

private theorem getD_stored (n : Nat) : (stored n).getD 0 = n := by cases n <;> rfl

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

def weight (slot : Slot) (parents : List Nat) (exclusive : Bool) (key : Nat) :=
  if tracks slot exclusive then parents.count key else 0

theorem many_count (parents : List Nat) (found : (loans.table exclusive)[key]? = stored n) :
    ((changeMany loans places slot parents add).table exclusive)[key]? =
      stored (if add then n+weight slot parents exclusive key else n-weight slot parents exclusive key) := by
  change _ = stored (inc n (weight slot parents exclusive key) add)
  induction parents generalizing n loans with
  | nil => simpa [changeMany,weight,inc] using found
  | cons p ps ih =>
    let d := weight slot [p] exclusive key
    have next : ((loans.change places slot p add).table exclusive)[key]? = stored (inc n d add) := by
      rw [change_table]
      by_cases yes : tracks slot exclusive
      · simp only [if_pos yes,adjust_count found]
        by_cases eq : p = key <;> simp [d,weight,yes,eq]
      · simpa [yes,d,weight,inc] using found
    have eq : weight slot (p::ps) exclusive key = d + weight slot ps exclusive key := by
      by_cases active : tracks slot exclusive <;> by_cases match_ : p = key <;>
        simp [d,weight,match_,active,Nat.add_comm]
    change ((changeMany (loans.change places slot p add) places slot ps add).table exclusive)[key]? = _
    rw [ih next,eq]
    cases add <;> simp [inc,Nat.add_assoc,Nat.sub_sub]

abbrev Contents := Nat → SlotState

def mass (slots : Array Slot) (read : Contents) (exclusive : Bool) (key : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass slots read exclusive key n + weight slots[n]! (read n).parents exclusive key

variable {read next : Contents} {slots : Array Slot} {key i n : Nat}

theorem mass_eq (same : ∀ i < n, read i = next i) : mass slots read ex key n = mass slots next ex key n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mass,same n (by omega),ih (fun i h => same i (by omega))]

private theorem mass_le (h : i < n) : weight slots[i]! (read i).parents ex key ≤ mass slots read ex key n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [mass]
    by_cases done : i = n
    · subst i; omega
    have le := ih (by omega)
    omega

theorem mass_replace (bound : i < n) (same : ∀ j < n, j ≠ i → read j = next j) :
    mass slots next ex key n = mass slots read ex key n -
      weight slots[i]! (read i).parents ex key + weight slots[i]! (next i).parents ex key := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [mass,mass]
    by_cases last : i = n
    · subst i
      rw [mass_eq (read:=read) (next:=next) (fun j h => same j (by omega) (by omega))]
      omega
    have le := mass_le (slots:=slots) (read:=read) (ex:=ex) (key:=key) (show i<n by omega)
    rw [ih (by omega) (fun j h diff => same j (by omega) diff),same n (by omega) (Ne.symm last)]
    omega

private theorem weight_nonzero : weight slot parents ex key ≠ 0 ↔ tracks slot ex ∧ key ∈ parents := by
  unfold weight
  by_cases yes : tracks slot ex <;> simp [yes,List.count_eq_zero]

theorem mass_positive : mass slots read ex key n ≠ 0 ↔ ∃ i < n, tracks slots[i]! ex ∧ key ∈ (read i).parents := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass]
    constructor
    · intro positive
      by_cases earlier : mass slots read ex key n = 0
      · exact ⟨n,by omega,weight_nonzero.mp (by omega)⟩
      obtain ⟨i,hi,ok⟩ := ih.mp earlier
      exact ⟨i,by omega,ok⟩
    · rintro ⟨i,hi,ok⟩
      have le := mass_le (slots:=slots) (read:=read) (ex:=ex) (key:=key) hi
      have not_ := weight_nonzero.mpr ok
      rw [mass] at le
      omega

def Counts (loans : PlaceLoans) (slots : Array Slot) (n : Nat) (read : Contents) :=
  ∀ ex key, (loans.table ex)[key]? = stored (mass slots read ex key n)

theorem Counts.empty : Counts {} slots 0 read := by
  intro ex key
  cases ex <;> simp [table,mass,stored]

theorem Counts.add (h : Counts loans slots n read) :
    Counts (changeMany loans places slots[n]! (read n).parents true) slots (n+1) read :=
  fun ex key => many_count _ (h ex key)

theorem Counts.congr (h : Counts loans slots n read) (same : ∀ i < n, read i = next i) : Counts loans slots n next := by
  intro ex key
  rw [←mass_eq same]
  exact h ex key

theorem Counts.replace (h : Counts loans slots n read) (bound : i < n) (same : ∀ j < n, j ≠ i → read j = next j) :
    Counts (changeMany (changeMany loans places slots[i]! (read i).parents false) places slots[i]! (next i).parents true)
      slots n next := by
  intro ex key
  rw [mass_replace bound same]
  exact many_count _ (many_count _ (h ex key))

def Indexed (loans : PlaceLoans) (slots : Array Slot) (state : Array SlotState) := Counts loans slots state.size (state[·]!)

theorem Indexed.member (h : Indexed loans slots state) :
    (loans.table ex).contains key ↔ ∃ i < state.size, tracks slots[i]! ex ∧ key ∈ state[i]!.parents := by
  rw [←mass_positive,Std.HashMap.contains_eq_isSome_getElem?,h]
  unfold stored
  split <;> simp_all

theorem Indexed.held (h : Indexed loans slots state) :
    loans.roots.contains key ↔ ∃ i < state.size, key ∈ state[i]!.parents := by
  simpa [table,tracks] using h.member (ex:=false) (key:=key)

theorem Indexed.exclusive (h : Indexed loans slots state) :
    loans.mutableRoots.contains key ↔ ∃ i < state.size, slots[i]!.ty.isExclusiveView ∧ key ∈ state[i]!.parents := by
  simpa [table,tracks] using h.member (ex:=true) (key:=key)

theorem retained (s : SlotState) : s.retains key ↔ key ∈ s.parents := by
  cases s <;> simp [SlotState.retains,SlotState.parents]
  rename_i roots
  cases roots <;> simp [LoanOrigin.contains,LoanOrigin.roots,or_assoc]

/-- The cached lookup gives the same answer as the full scan. -/
theorem Indexed.scan (h : Indexed loans slots state) : loans.roots.contains key = SlotState.hasLoan state key := by
  apply Bool.eq_iff_iff.mpr
  rw [h.held,SlotState.hasLoan,Array.any_eq_true]
  constructor
  · rintro ⟨i,hi,mem⟩
    rw [getElem!_pos state i hi] at mem
    exact ⟨i,hi,(retained _).mpr mem⟩
  · rintro ⟨i,hi,mem⟩
    exact ⟨i,hi,by rw [getElem!_pos state i hi]; exact (retained _).mp mem⟩

end Vive.Core.Check.PlaceLoans
