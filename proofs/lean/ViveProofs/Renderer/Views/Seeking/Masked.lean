-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ByteScanProof
import ViveProofs.Renderer.Views.Seeking.Distance

/-! A zero difference means every byte of a group passes. A
    rejected group leaves the search to the next, smaller width. -/
namespace ViveProofs.Renderer.Views.Seeking.Masked
open Vive C.Views C.Views.Seeking C.Views.Seeking.Masked
open Core.BytePredicateRun (masked_append)

variable {big : Bool} {bits val : BitVec 8} {r : Nat → Option UInt8} {pos size : Nat}

private abbrev Covers (p : Nat → Prop) (i n : Nat) := ∀ j, j < n → p (i+j)
private abbrev Ready (r : Nat → Option UInt8) := Covers (fun i => (r i).isSome)
private abbrev Passed (bits val : BitVec 8) (r : Nat → Option UInt8) :=
  Covers (fun i => ∃ x, r i = some x ∧ x.toBitVec &&& bits = val)

private theorem sub (h : Covers p pos size) (le : i+n ≤ size) : Covers p (pos+i) n := by
  intro j hj
  rw [Nat.add_assoc]
  exact h _ (by omega)

private theorem join (a : Covers p pos n) (b : Covers p (pos+n) k) : Covers p pos (n+k) := by
  intro j hj
  if left : j < n then exact a j left
  else
    have at_ := b (j-n) (by omega)
    rwa [show pos+n+(j-n) = pos+j by omega] at at_

private theorem packed (h : Ready r pos size) :
    ∃ word, pack big r pos size = some word ∧
      (word &&& fill bits size = fill val size → Passed bits val r pos size) := by
  induction size generalizing pos with
  | zero => exact ⟨_,rfl,fun _ _ hj => by omega⟩
  | succ n ih =>
    let first := if big then n else 0
    let start := if big then 0 else 1
    have ord : first = n ∧ start = 0 ∨ first = 0 ∧ start = 1 := by cases big <;> simp [first,start]
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (h first (by omega))
    obtain ⟨xs,tail_,ok⟩ := ih (sub h (i:=start) (n:=n) (by omega))
    refine ⟨xs ++ x.toBitVec,?_,?_⟩
    · dsimp only [first,start] at hx tail_
      simp [pack,hx,tail_]
    intro same
    have eq : ((xs ++ x.toBitVec &&& (fill bits n ++ bits)) == (fill val n ++ val)) :=
      beq_iff_eq.mpr same
    rw [masked_append] at eq
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    intro j hj
    if same : j = first then subst j; exact ⟨x,hx,eq.2⟩
    else
      have here := ok eq.1 (j-start) (by omega)
      rwa [show pos+start+(j-start) = pos+j by omega] at here

private theorem compared (h : Ready r pos (8*words)) :
    ∃ diff, difference big bits val r pos words = some diff ∧
      (diff = 0 → Passed bits val r pos (8*words)) := by
  induction words generalizing pos with
  | zero => exact ⟨_,rfl,fun _ _ hj => by omega⟩
  | succ n ih =>
    obtain ⟨x,hx,ok⟩ := packed (big:=big) (bits:=bits) (val:=val) (sub h (i:=0) (n:=8) (by omega))
    simp only [Nat.add_zero] at hx ok
    obtain ⟨y,hy,rest⟩ := ih (sub h (i:=8) (n:=8*n) (by omega))
    refine ⟨((x &&& fill bits 8) ^^^ fill val 8) ||| y,by simp [difference,hx,hy],?_⟩
    intro zero
    obtain ⟨left,right⟩ := BitVec.or_eq_zero_iff.mp zero
    rw [show 8*(n+1) = 8+8*n by omega]
    exact join (ok (BitVec.xor_eq_zero_iff.mp left)) (rest right)

private theorem skipped (h : Ready r pos (8*words*n)) :
    ∃ k, groups big bits val r words pos n = some k ∧ k ≤ 8*words*n ∧ Passed bits val r pos k := by
  induction n generalizing pos with
  | zero => exact ⟨0,rfl,by omega,fun _ hj => by omega⟩
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    obtain ⟨x,hx,ok⟩ := compared (big:=big) (bits:=bits) (val:=val) (sub h (i:=0) (n:=8*words) (by omega))
    simp only [Nat.add_zero] at hx ok
    if hit : x = 0#64 then
      obtain ⟨k,hk,le,rest⟩ := ih (sub h (i:=8*words) (n:=8*words*n) (by omega))
      exact ⟨8*words+k,by simp [groups,hx,hit,hk],by omega,join (ok hit) rest⟩
    else exact ⟨0,by simp [groups,hx,hit],by omega,fun _ hj => by omega⟩

variable {d : Descriptor} {m : Heap} {i key bound : UInt64}

private abbrev bytes (d : Descriptor) (m : Heap) (i : UInt64) (j : Nat) :=
  d.load? m (i+j.toUInt64)

private theorem live (ready : Lanes.Readable d m) (room : Lanes.Guarded i bound d.len count) :
    Ready (bytes d m i) 0 count := by
  intro j hj
  rw [Nat.zero_add]
  apply ready
  exact (Lanes.bound (Lanes.tail (room (by omega)) (k:=j) (by omega)) (by omega)).2

private theorem address (idx : UInt64) (n : Nat) : idx+(n+1).toUInt64 = idx+1+n.toUInt64 :=
  (congrArg (fun k => Lanes.cursor idx k) (Nat.add_comm n 1)).trans (Lanes.cursor_add idx 1 n)

private theorem consume (le : size ≤ count) (good : Passed bits val (bytes d m i) 0 size) :
    (Query.masked bits val).scan key d m i count =
      ((Query.masked bits val).scan key d m (i+size.toUInt64) (count-size)).map (size+·) := by
  induction size generalizing i count with
  | zero => simp
  | succ n ih =>
    cases count with
    | zero => omega
    | succ count =>
      obtain ⟨x,hx,hit⟩ := good 0 (by omega)
      simp [bytes] at hx
      have tail_ : Passed bits val (bytes d m (i+1)) 0 n := by
        intro j hj
        simpa only [Nat.zero_add,bytes,address] using good (j+1) (by omega)
      have rest := ih (count:=count) (by omega) tail_
      rw [Query.scan,hx,address,Nat.succ_sub_succ_eq_sub]
      cases got : (Query.masked bits val).scan key d m (i+1+n.toUInt64) (count-n) <;>
        simp [Query.permit,hit,rest,got,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem bulk (safe : Ready (bytes d m i) 0 count) :
    ∃ n k, groups big bits val (bytes d m i) 8 0 (count/64) = some n ∧
      groups big bits val (bytes d m i) 1 n ((count-n)/8) = some k ∧
      (Query.masked bits val).scan key d m i count =
        ((Query.masked bits val).scan key d m (i+(n+k).toUInt64) (count-(n+k))).map (n+k+·) := by
  obtain ⟨n,first,leN,passN⟩ := skipped (big:=big) (bits:=bits) (val:=val) (words:=8) (n:=count/64)
    (sub safe (i:=0) (by omega))
  obtain ⟨k,second,leK,passK⟩ := skipped (big:=big) (bits:=bits) (val:=val) (words:=1) (n:=(count-n)/8)
    (sub safe (i:=n) (by omega))
  refine ⟨n,k,first,by simpa using second,consume (by omega) (join passN passK)⟩

/-- The two probes, wide groups and scalar tail find exactly the
    first rejected byte or the end of the fitted span, in either byte order. -/
theorem found (big : Bool) (ready : Lanes.Readable d m) (room : Lanes.Guarded i bound d.len count) :
    C.Views.Seeking.Masked.find big bits val key d m i count = Query.scan (.masked bits val) key d m i count := by
  have safe := live ready room
  cases count with
  | zero => rfl
  | succ t =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (safe 0 (by omega))
    simp [bytes] at hx
    by_cases first : x.toBitVec &&& bits = val
    · obtain ⟨n,k,a,b,ok⟩ := bulk (big:=big) (bits:=bits) (val:=val) (key:=key) safe
      by_cases large : 8 ≤ t+1
      · obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (safe 1 (by omega))
        simp [bytes] at hy
        by_cases second : y.toBitVec &&& bits = val
        · rw [ok]
          simp [C.Views.Seeking.Masked.find,large,hx,hy,first,second,a,b]
        · cases t with
          | zero => omega
          | succ t => simp [C.Views.Seeking.Masked.find,large,hx,hy,first,second,Query.scan,Query.permit]
      · rw [ok]
        simp [C.Views.Seeking.Masked.find,large,hx,first,a,b]
    · simp [C.Views.Seeking.Masked.find,hx,first,Query.scan,Query.permit]

end ViveProofs.Renderer.Views.Seeking.Masked
