-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.BitMask
import Vive.Frontend.Frames
import Vive.Identifier.Distinct

/-! Compare explicit frame states in physical slot order. -/
namespace Vive.FrameSyntax

open SourceSlots (Field)
open Analysis.Indexed (firstPositions firstPositions_eq)

/-- The layout reads live fields in declaration order. -/
def Frame.layout (f : Frame) (names : List String) :=
  Analysis.withMembers names.length names (f.fields.map Field.name).filter

theorem Frame.layout_eq_iff (f : Frame) (a b : List String) :
    f.layout a = f.layout b ↔ ∀ n ∈ f.fields.map Field.name, n ∈ a ↔ n ∈ b := by
  constructor
  · intro same n field
    simpa [Frame.layout,field] using congrArg (n ∈ ·) same
  · intro agree
    apply List.filter_congr
    intro n field
    exact Bool.eq_iff_iff.mpr (by simpa using agree n field)

@[inline] private def mark (pos : Std.HashMap String Nat) (row : Array UInt64) (n : String) :=
  match pos[n]? with
  | none => row
  | some i => row.modify (i/64) (· ||| BitMask.wordBit (i%64))

private def nonzero (row : Array UInt64) :=
  Analysis.Indexed.filterMapRev row.toList fun i w => if w != 0 then some (w,i) else none

/-- Look up the fields in each state once. Keep only occupied words so
    sparse states can share a wide frame without storing a full array each. -/
private def keys (f : Frame) :=
  let pos := firstPositions f.fields Field.name
  let initial := Array.replicate ((f.fields.length+63)/64) 0
  f.states.map fun s => nonzero (s.2.foldl (mark pos) initial)

def Frame.checkLayouts (f : Frame) : Result Unit :=
  match f.states with
  | [] | [_] => .ok ()
  | states =>
    let layouts := keys f
    match duplicate? layouts with
    | none => .ok ()
    | some live =>
      let names := (states.zip layouts).filterMap fun (s,slots) => if slots == live then some s.1 else none
      let pair := "' and '".intercalate (names.take 2).reverse
      .error s!"frame {f.name} states '{pair}' have the same live fields. Use a resource type for distinct protocol phases."

private def bit (row : Array UInt64) (q j : Nat) := (row[q]?.getD 0).toNat.testBit j

private theorem updated (h : q < row.size) :
    bit (row.modify (i/64) (· ||| BitMask.wordBit (i%64))) q j ↔
      bit row q j ∨ (i/64 = q ∧ i%64 = j) := by
  by_cases word : i/64 = q
  · simp [bit,Array.getElem_modify,h,word,UInt64.toNat_or,BitMask.wordBit_nat (i:=i%64) (by omega),
      Nat.testBit_or,Nat.testBit_two_pow]
  · simp [bit,Array.getElem?_modify,word]

private theorem marked (ns : List String) (pos) (row) :
    (ns.foldl (mark pos) row).size = row.size ∧ ∀ q < row.size, ∀ j,
    bit (ns.foldl (mark pos) row) q j ↔ bit row q j ∨
      ∃ n ∈ ns, ∃ i, pos[n]? = some i ∧ i/64 = q ∧ i%64 = j := by
  induction ns generalizing row with
  | nil => simp
  | cons n ns ih =>
    simp only [List.foldl_cons,mark]
    cases hp : pos[n]? with
    | none => simpa [hp] using ih row
    | some i =>
      obtain ⟨size,rest⟩ := ih (row.modify (i/64) (· ||| BitMask.wordBit (i%64)))
      simp only [Array.size_modify] at size rest
      refine ⟨size,fun q h j => ?_⟩
      rw [rest q h,updated h]
      simp [hp,or_assoc]

private theorem nonzero_eq (size : a.size = b.size) : nonzero a = nonzero b ↔ a = b := by
  refine ⟨fun h => Array.ext size ?_, congrArg nonzero⟩
  intro i ha hb
  have eq (v : UInt64) := congrArg ((v,i) ∈ ·) h
  simp [nonzero,Analysis.Indexed.filterMapRev,List.mem_zipIdx_iff_getElem?,←and_assoc,ha,hb] at eq
  by_cases zero : a[i] = 0
  · by_cases other : b[i] = 0
    · exact zero.trans other.symm
    · exact (eq b[i] other).mpr rfl
  · exact ((eq a[i] zero).mp rfl).symm

private theorem distinct (f : Frame) : (keys f).Nodup ↔ (f.states.map fun s => f.layout s.2).Nodup := by
  let pos := firstPositions f.fields Field.name
  let width := (f.fields.length+63)/64
  let initial : Array UInt64 := .replicate width 0
  let row (ns : List String) := ns.foldl (mark pos) initial
  have size ns : (row ns).size = width := (marked ns pos initial).1.trans Array.size_replicate
  have read ns q (h : q < width) j : bit (row ns) q j ↔
      ∃ n ∈ ns, ∃ i, pos[n]? = some i ∧ i/64 = q ∧ i%64 = j := by
    simpa [bit,initial,h,row] using (marked ns pos initial).2 q (by simpa [initial] using h) j
  have field {n : String} {i : Nat} (h : pos[n]? = some i) : ∃ l, (f.fields[i]'l).name = n := by
    simp only [pos,firstPositions_eq] at h
    obtain ⟨l,e,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    exact ⟨l,eq_of_beq e⟩
  have eq (a b : List String) : nonzero (row a) = nonzero (row b) ↔ f.layout a = f.layout b := by
    have sizes := (size a).trans (size b).symm
    rw [nonzero_eq sizes,Frame.layout_eq_iff]
    constructor
    · intro same n hn
      obtain ⟨x,hx,e⟩ := List.mem_map.mp hn
      obtain ⟨i,known⟩ : ∃ i, pos[n]? = some i :=
        ⟨_,(firstPositions_eq ..).trans (List.findIdx?_eq_some_of_exists ⟨x,hx,by simp [e]⟩)⟩
      obtain ⟨lim,name⟩ := field known
      have slot ns : bit (row ns) (i/64) (i%64) ↔ n ∈ ns := by
        rw [read ns _ (by unfold width; omega)]
        constructor
        · rintro ⟨y,hy,k,h,w,j⟩
          have : k = i := by omega
          subst k
          obtain ⟨_,e⟩ := field h
          exact e.symm.trans name ▸ hy
        · exact fun h => ⟨n,h,i,known,rfl,rfl⟩
      rw [←slot,←slot,same]
    · intro same
      apply Array.ext sizes
      intro q ha hb
      rw [←UInt64.toNat_inj]
      apply Nat.eq_of_testBit_eq
      intro j
      have h : q < width := size a ▸ ha
      have matched : bit (row a) q j ↔ bit (row b) q j := by
        rw [read _ _ h,read _ _ h]
        apply exists_congr
        intro n
        cases hit : pos[n]? with
        | none => simp
        | some i =>
          obtain ⟨_,e⟩ := field hit
          simp [same n (List.mem_map.mpr ⟨_,List.getElem_mem _,e⟩)]
      simpa [bit,ha,hb] using Bool.eq_iff_iff.mpr matched
  change (f.states.map fun s => nonzero (row s.2)).Nodup ↔ _
  simp only [List.Nodup,List.pairwise_map,ne_eq,eq]

theorem Frame.checkLayouts_ok_iff (f : Frame) : f.checkLayouts = .ok () ↔
    (f.states.map fun s => f.layout s.2).Nodup := by
  unfold Frame.checkLayouts
  split <;> simp_all
  rw [←distinct,←duplicate?_none]
  split <;> simp_all

end Vive.FrameSyntax
