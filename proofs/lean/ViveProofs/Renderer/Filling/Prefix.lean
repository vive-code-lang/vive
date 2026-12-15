-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Memory
namespace Vive.C.Filling
open Scalar (Place)
open Exchange (Address Heap)
open Compaction.Rearrange (Path)

/-- The entry snapshot is independent of the heap being updated. A
    whole typed assignment publishes exactly the destination leaves. -/
def put (dst : Place) (paths : List Path) (value : Path → Option β)
    (h : Heap β) (i : Nat) : Heap β := fun loc =>
  if loc.root = .cell dst i ∧ loc.path ∈ paths then value loc.path else h loc

theorem assigned (indices : List Nat) (member : p ∈ paths) :
    indices.foldl (put dst paths value) h ⟨.cell dst i,p⟩ =
      if i ∈ indices then value p else h ⟨.cell dst i,p⟩ := by
  induction indices generalizing h with
  | nil => rfl
  | cons k rest ih =>
    rw [List.foldl_cons,ih]
    by_cases hit : i ∈ rest <;> simp [hit,put,member]

theorem unchanged (indices : List Nat)
    (away : ∀ i ∈ indices, ∀ p ∈ paths, loc ≠ Address.mk (.cell dst i) p) :
    indices.foldl (put dst paths value) h loc = h loc := by
  induction indices generalizing h with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons,ih (fun j hit => away j (.tail _ hit))]
    unfold put
    split
    · rename_i same
      cases loc
      cases same.1
      exact (away i (.head _) _ same.2 rfl).elim
    · rfl

private def written (dst : Place) (ps : List Path) (v : Path → Option β) (h : Heap β) (lo width : Nat) :=
  (List.range' lo width).foldl (put dst ps v) h

private def copied (dst : Place) (ps : List Path) (source : Heap β) (offset : Nat)
    (h : Heap β) (i : Nat) :=
  put dst ps (fun p => source ⟨.cell dst (i-offset),p⟩) h i

private theorem equal_writes (is : List Nat)
    (same : ∀ i ∈ is, ∀ p ∈ ps, source ⟨.cell dst (i-offset),p⟩ = v p) :
    is.foldl (copied dst ps source offset) h = is.foldl (put dst ps v) h := by
  induction is generalizing h with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons,List.foldl_cons,ih (fun j hit => same j (.tail _ hit))]
    congr 1
    funext loc
    unfold copied put
    split
    · rename_i hit; exact same i (.head _) loc.path hit.2
    · rfl

private def chunk (head : Option Nat) (cap k remaining : Nat) :=
  if head.isNone then min remaining (cap+1) else min (min remaining k) (cap+1)

/-- Each memcpy reads a disjoint initialized prefix. A short head must
    grow before it can supply the entire source window. -/
private def reuse (dst : Place) (ps : List Path) (head : Option Nat)
    (cap lo k remaining : Nat) (h : Heap β) : Heap β :=
  if 0 < remaining ∧ 0 < k then
    let n := chunk head cap k remaining
    let next := (List.range' (lo+k) n).foldl (copied dst ps h k) h
    reuse dst ps head cap lo (k+n) (remaining-n) next
  else h
termination_by remaining
decreasing_by unfold chunk; split <;> omega

private theorem reuse_written (k remaining : Nat) (positive : 0 < k)
    (full : head = none → remaining > 0 → cap < k) :
    reuse dst ps head cap lo k remaining (written dst ps v h lo k) =
      written dst ps v h lo (k+remaining) := by
  rw [reuse]
  split
  · let n := chunk head cap k remaining
    have fit : n ≤ k ∧ n ≤ remaining := by
      unfold n chunk
      cases head with
      | none => have := full rfl (by omega); simp; omega
      | some => simp; omega
    have copies : ∀ i ∈ List.range' (lo+k) n, ∀ p ∈ ps,
        written dst ps v h lo k ⟨.cell dst (i-k),p⟩ = v p := by
      intro i at_ p mem
      rw [written,assigned _ mem,if_pos]
      rw [List.mem_range'_1] at at_ ⊢
      omega
    dsimp only
    rw [equal_writes _ copies]
    have more : (List.range' (lo+k) n).foldl (put dst ps v) (written dst ps v h lo k) =
        written dst ps v h lo (k+n) := by rw [written,written,←List.foldl_append,List.range'_append_1]
    have next : head = none → remaining-n > 0 → cap < k+n := by
      intro plain rem; have := full plain (by omega); omega
    rw [more,reuse_written (k+n) (remaining-n) (by omega) next]
    have all : k+n+(remaining-n) = k+remaining := by omega
    rw [all]
  · have zero : remaining = 0 := by omega
    rw [zero,Nat.add_zero]
termination_by remaining
decreasing_by unfold chunk; split <;> omega

def reusePrefix (dst : Place) (ps : List Path) (v : Path → Option β) (h : Heap β)
    (lo width : Nat) (head : Option Nat) (cap : Nat) (initial : Nat → List Nat) :=
  let k := min width (head.getD cap+1)
  reuse dst ps head cap lo k (width-k) ((initial k).foldl (put dst ps v) h)

theorem reusePrefix_ordered (covers : ∀ k i, i ∈ initial k ↔ i ∈ List.range' lo k) :
    reusePrefix dst ps v h lo width head cap initial =
      (List.range' lo width).foldl (put dst ps v) h := by
  have start (k : Nat) : (initial k).foldl (put dst ps v) h = written dst ps v h lo k := by
    unfold written
    funext loc
    by_cases hit : ∃ i p, p ∈ ps ∧ loc = Address.mk (.cell dst i) p
    · obtain ⟨i,p,member,rfl⟩ := hit
      simp only [assigned _ member,covers]
    · have away (is : List Nat) : ∀ i ∈ is, ∀ p ∈ ps, loc ≠ Address.mk (.cell dst i) p := by
        intro i _ p mem located; exact hit ⟨i,p,mem,located⟩
      rw [unchanged _ (away _),unchanged _ (away _)]
  unfold reusePrefix
  dsimp only
  rw [start]
  by_cases pos : width = 0
  · subst width; simp [reuse,written]
  · let k := min width (head.getD cap+1)
    have full : head = none → width-k > 0 → cap < k := by
      intro e; subst head; simp [k]; omega
    have fit : k+(width-k) = width := by unfold k; omega
    rw [reuse_written _ _ (by omega) full,fit,written]

end Vive.C.Filling
