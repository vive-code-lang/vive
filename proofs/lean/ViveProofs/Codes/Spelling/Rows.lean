-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeNames.Pool
import ViveProofs.Codes.Header

/-! Relate the ordered spelling rows and their UInt64 indices to the
    original numbered declaration. -/
namespace ViveProofs.Codes
open Vive.Surface.Frame

/-- Every offset up to the pool limit fits its
    little-endian load, including a final offset exactly at a width boundary. -/
theorem index_layout {stop n : Nat} (fits : stop < 2 ^ 64) (bound_ : n ≤ stop) :
    let fmt := BytePool.layoutFor stop
    !fmt.bigEndian ∧ n < 2 ^ (8 * fmt.bytes) := by
  unfold BytePool.layoutFor
  split <;> try (split <;> try split)
  all_goals simp [Vive.Core.ByteLayout.bigEndian, Vive.Core.ByteLayout.bytes]; omega

/-- The entire sorted vocabulary follows the proposed progression. -/
theorem regular_iff (rows : Array (String × Nat)) (first step : Nat) :
    NameIndex.regular rows first step ↔
      ∀ i < rows.size, rows[i]!.2 = first + i * step := by
  unfold NameIndex.regular
  generalize rows.size = n
  induction n with
  | zero => simp [NameIndex.regular.go]
  | succ n ih =>
    simp only [NameIndex.regular.go, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨last,row⟩ i bound
      if final : i = n then simpa [final] using last
      else exact row i (by omega)
    · intro row
      exact ⟨row _ (by omega),fun i h => row i (by omega)⟩

/-- For a regular vocabulary, word subtraction and exact division
    recover the index of each declared tag despite wrapping. -/
theorem index_stride {rows : Array (String × Nat)} {tag first step : UInt64}
    (regular : NameIndex.regular rows first.toNat step.toNat) (stride : step ≠ 0)
    (bound_ : i < rows.size) (key : rows[i]!.2 < 2^64) :
    let distance := tag - first
    (distance / step).toNat = i ∧ distance % step = 0 ↔ tag.toNat = rows[i]!.2 := by
  rw [(regular_iff ..).mp regular i bound_] at key ⊢
  have positive : 0 < step.toNat :=
    Nat.pos_of_ne_zero (fun eq => stride (UInt64.toNat_inj.mp (by simpa using eq)))
  let d := (tag - first).toNat
  have cancel : d = i * step.toNat ↔ tag.toNat = first.toNat + i * step.toNat := by
    unfold d
    rw [UInt64.toNat_sub]
    have := tag.toNat_lt
    omega
  dsimp only
  rw [←UInt64.toNat_inj,UInt64.toNat_zero,UInt64.toNat_mod,UInt64.toNat_div,←cancel]
  change d / step.toNat = i ∧ d % step.toNat = 0 ↔ d = i * step.toNat
  constructor
  · rintro ⟨quot,rem⟩
    have same := Nat.mod_add_div d step.toNat
    rw [quot,rem,Nat.zero_add,Nat.mul_comm] at same
    exact same.symm
  · intro eq
    rw [eq]
    simp [positive]

/-- Passing both emitted tests is equivalent to membership. Neither
    a hole nor a value below the first tag can pass. -/
theorem accepts_tag {rows : Array (String × Nat)} {tag first step : UInt64}
    (regular : NameIndex.regular rows first.toNat step.toNat) (stride : step ≠ 0)
    (keys : ∀ i < rows.size, rows[i]!.2 < 2^64) :
    let distance := tag - first
    (distance / step).toNat < rows.size ∧ distance % step = 0 ↔
      ∃ i < rows.size, tag.toNat = rows[i]!.2 := by
  constructor
  · rintro ⟨bound_,exact_⟩
    exact ⟨_,bound_,(index_stride regular stride bound_ (keys _ bound_)).mp ⟨rfl,exact_⟩⟩
  · rintro ⟨i,bound_,tag_⟩
    obtain ⟨rfl,exact_⟩ := (index_stride regular stride bound_ (keys i bound_)).mpr tag_
    exact ⟨bound_,exact_⟩

/-- Reordering preserves the source members. A range describes the
    complete reordered sequence. -/
theorem ordered_members (members : Array Entry) :
    let placed := NameIndex.arrange members
    placed.1.toList.Perm members.toList ∧
      ∀ first step, placed.2 = .range first step → NameIndex.range? placed.1 = some (.range first step) := by
  unfold NameIndex.arrange
  cases head : NameIndex.range? members with
  | some idx => simp [head]
  | none =>
    cases rest : NameIndex.range? (members.toList.mergeSort fun a b => a.2 ≤ b.2).toArray <;>
      simp [rest,List.mergeSort_perm]

/-- The emitted pool has one spelling per ordered row. -/
theorem spelling_order (g : CodeGroup) :
    let placed := NameIndex.arrange g.members
    g.spellings.1 = placed.2 ∧ g.spellings.2.size = placed.1.size := by
  rw [CodeGroup.spellings,g.namePool.get.property,NameIndex.pack]
  cases NameIndex.arrange g.members
  exact ⟨rfl,rfl⟩

private theorem progression (hit : NameIndex.range? rows = some (.range first step)) :
    NameIndex.regular rows first step ∧ step = rows[1]?.elim 1 (fun item => item.2 - first) := by
  dsimp only [NameIndex.range?] at hit
  split at hit
  · cases Option.some.inj hit
    exact ⟨by assumption,rfl⟩
  · contradiction

private theorem bounds (model : Group g toks) {rows : Array Entry}
    (perm : rows.toList.Perm g.members.toList)
    (hit : NameIndex.range? rows = some (.range first step)) :
    first < 2^64 ∧ 0 < step ∧ step < 2^64 ∧ ∀ i < rows.size, rows[i]!.2 < 2^64 := by
  have keys (i : Nat) (bound_ : i < rows.size) : rows[i]!.2 < 2^64 := by
    rw [getElem!_pos rows i bound_]
    exact (model.index.legal.bounds _ (perm.mem_iff.mp (Array.mem_toList.mpr (Array.getElem_mem bound_)))).2
  have filled : 0 < rows.size := by
    have same := perm.length_eq
    have full := model.numbered.1
    have : 0 < g.members.toList.length := List.length_pos_iff.mpr full
    simp only [Array.length_toList] at *
    omega
  obtain ⟨regular,stepDef⟩ := progression hit
  have tag := (regular_iff ..).mp regular
  have one := tag 0 filled
  have firstOk : first < 2^64 := by have := keys 0 filled; omega
  if two : 1 < rows.size then
    have unique := (perm.map Prod.snd).nodup_iff.mpr model.index.legal.values
    have distinct := List.pairwise_iff_getElem.mp unique 0 1
      (by simpa using filled) (by simpa using two) (by decide)
    have diff : rows[0]!.2 ≠ rows[1]!.2 := by
      simpa [getElem!_pos rows 0 filled,getElem!_pos rows 1 two] using distinct
    have next := tag 1 two
    have inWord := keys 1 two
    exact ⟨firstOk,by omega,by omega,keys⟩
  else
    simp [getElem?_neg rows 1 two] at stepDef
    exact ⟨firstOk,by omega,by omega,keys⟩

/-- The selected arithmetic row carries this name exactly when the
    original declaration assigned it the requested tag. -/
theorem Group.named_row (model : Group g tokens) (tag : UInt64) (name : String)
    (emitted : g.spellings.1 = .range first step) :
    let distance := tag - first.toUInt64
    let pos := (distance / step.toUInt64).toNat
    pos < g.spellings.2.size ∧ distance % step.toUInt64 = 0 ∧
      (NameIndex.arrange g.members).1[pos]!.1 = name ↔ Has tokens name tag.toNat := by
  let rows := (NameIndex.arrange g.members).1
  obtain ⟨index,count⟩ := spelling_order g
  obtain ⟨perm,at_⟩ := ordered_members g.members
  have hit : NameIndex.range? rows = some (.range first step) := at_ _ _ (index.symm.trans emitted)
  obtain ⟨lo,nonzero,hi,keys⟩ := bounds model perm hit
  have firstWord : first.toUInt64.toNat = first := by simp [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt lo]
  have stepWord : step.toUInt64.toNat = step := by simp [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hi]
  have stride : step.toUInt64 ≠ 0 := by
    intro eq
    rw [eq,UInt64.toNat_zero] at stepWord
    omega
  have regular : NameIndex.regular rows first.toUInt64.toNat step.toUInt64.toNat := by
    rw [firstWord,stepWord]
    exact (progression hit).1
  let pos := ((tag - first.toUInt64) / step.toUInt64).toNat
  rw [count]
  change pos < rows.size ∧ _ ∧ rows[pos]!.1 = name ↔ _
  constructor
  · rintro ⟨bound_,exact_,spelling⟩
    have value := (index_stride (tag:=tag) regular stride bound_ (keys _ bound_)).mp ⟨rfl,exact_⟩
    rw [getElem!_pos rows pos bound_] at value spelling
    refine ⟨_,model.numbered,?_⟩
    rw [value,←spelling]
    exact perm.mem_iff.mp (Array.mem_toList.mpr (Array.getElem_mem bound_))
  · rintro ⟨_,numbered,member⟩
    rw [←model.numbered.unique numbered] at member
    have mem : (name,tag.toNat) ∈ rows := Array.mem_toList.mp (perm.mem_iff.mpr member)
    obtain ⟨i,bound_,entry⟩ := Array.getElem_of_mem mem
    have atRow : rows[i]! = (name,tag.toNat) := by rw [getElem!_pos rows i bound_,entry]
    obtain ⟨selected,exact_⟩ :=
      (index_stride (tag:=tag) regular stride bound_ (keys i bound_)).mpr (by rw [atRow])
    change pos = i at selected
    exact ⟨selected.symm ▸ bound_,exact_,by rw [selected,atRow]⟩

/-- The arithmetic tests admit exactly the declared tags. -/
theorem Group.accepts_name (model : Group g tokens) (tag : UInt64)
    (emitted : g.spellings.1 = .range first step) :
    let distance := tag - first.toUInt64
    (distance / step.toUInt64).toNat < g.spellings.2.size ∧ distance % step.toUInt64 = 0 ↔
      ∃ name, Has tokens name tag.toNat := by
  constructor
  · rintro ⟨bound_,exact_⟩
    exact ⟨_,(model.named_row tag _ emitted).mp ⟨bound_,exact_,rfl⟩⟩
  · rintro ⟨name,member⟩
    obtain ⟨bound_,exact_,_⟩ := (model.named_row tag name emitted).mpr member
    exact ⟨bound_,exact_⟩

private theorem ordered (xs : List Entry) :
    (xs.mergeSort fun a b => a.2 ≤ b.2).Pairwise fun a b => a.2 ≤ b.2 := by
  let le := fun a b : Entry => decide (a.2 ≤ b.2)
  have trans (a b c : Entry) : le a b → le b c → le a c := by simp only [le,decide_eq_true_eq]; omega
  have total (a b : Entry) : le a b || le b a := by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; omega
  simpa [le] using List.sorted_mergeSort trans total xs

private theorem sparse_shape {members : Array Entry}
    (hit : (NameIndex.arrange members).2 = .sorted keys) :
    let rows := (NameIndex.arrange members).1
    rows.toList.Pairwise (fun a b => a.2 ≤ b.2) ∧ keys = BytePool.words (rows.map Prod.snd) 8 := by
  have rangeOnly (rows : Array Entry) : NameIndex.range? rows ≠ some (.sorted keys) := by
    simp [NameIndex.range?]
  unfold NameIndex.arrange at *
  cases h : NameIndex.range? members with
  | some index =>
    simp [h] at hit
    exact (rangeOnly _ (hit ▸ h)).elim
  | none =>
    cases plan : NameIndex.range? (members.toList.mergeSort fun a b => a.2 ≤ b.2).toArray with
    | some index =>
      simp [h,plan] at hit
      exact (rangeOnly _ (hit ▸ plan)).elim
    | none =>
      simp [h,plan] at hit ⊢
      exact ⟨ordered _,hit.symm⟩

/-- The sparse alternative supplies a strictly ordered word key for
    each source row, at the same index as its spelling. -/
theorem Group.sparse_keys (model : Group g tokens) (hit : g.spellings.1 = .sorted keys) :
    let rows := (NameIndex.arrange g.members).1
    rows.toList.Perm g.members.toList ∧ rows.toList.Pairwise (fun a b => a.2 < b.2) ∧
      keys = BytePool.words (rows.map Prod.snd) 8 := by
  obtain ⟨perm,_⟩ := ordered_members g.members
  obtain ⟨order,table⟩ := sparse_shape ((spelling_order g).1.symm.trans hit)
  have unique := (perm.map Prod.snd).nodup_iff.mpr model.index.legal.values
  refine ⟨perm,List.pairwise_iff_getElem.mpr ?_,table⟩
  intro i j hi hj lt
  apply Nat.lt_of_le_of_ne (List.pairwise_iff_getElem.mp order i j hi hj lt)
  have distinct := List.pairwise_iff_getElem.mp unique i j (by simpa using hi) (by simpa using hj) lt
  simpa using distinct

end ViveProofs.Codes
