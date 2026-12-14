-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Bits.Lowest
import ViveProofs.Cost.Bits.Order
import ViveProofs.Cost.Worklist

/-! The executable loan-link traversal enumerates precisely the least
    reachable set and charges one bit test per outgoing edge occurrence.
    Its frontier and its discovered set use an arbitrary-width mask. -/
namespace ViveProofs.Cost.BitClosure

open Vive.Analysis (Links)
open Vive.Analysis.Links
open Vive.Analysis.BitClosure
open Bits (Inside Subset)
open Worklist (weight)

inductive Reaches (ps : Links) (seed : Nat) : Nat → Prop where
  | root (hit : seed.testBit i) : Reaches ps seed i
  | step (src : Reaches ps seed i) (dst : j ∈ neighbors ps i) : Reaches ps seed j

def Targets (width : Nat) (ps : Links) := ∀ i j, j ∈ neighbors ps i → j < width

theorem Reaches.bound (roots : Inside n seed) (targets : Targets n ps) : Reaches ps seed i → i < n
  | .root hit => roots _ hit
  | .step _ dst => targets _ _ dst

private theorem finite (ps : Links) (seed : Nat) : ∃ n, ∀ i, Reaches ps seed i → i < n := by
  have upper (xs : List Nat) : ∃ n, ∀ i ∈ xs, i < n := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨max (x+1) n,fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl|tail
      · omega
      have := h i tail
      omega
  obtain ⟨n,h⟩ := upper ps.toList.flatten
  refine ⟨max (seed.log2+1) n,fun _ => Reaches.bound ((Inside.full seed).mono (by omega)) ?_⟩
  intro i j hit
  by_cases ok : i < ps.size
  · have := h j (List.mem_flatten.mpr ⟨ps[i],Array.mem_toList.mpr (Array.getElem_mem ok),by simpa [neighbors,ok] using hit⟩)
    omega
  simp [neighbors,getElem?_neg ps i ok] at hit

/-- Unroll one pop and all of its neighbor tests at each step. -/
inductive Run (ps : Links) : State → List Nat → Nat → Prop where
  | done (zero : s.pending = 0) : Run ps s [] s.seen
  | pop (more : s.pending ≠ 0) (tail : Run ps (s.advance ps) xs out) :
      Run ps s ((lowest s.pending).log2 :: xs) out

theorem Run.result (h : Run ps s xs out) : walk ps s = out := by
  induction h with
  | done zero => rw [walk]; simp [zero]
  | pop more _ ih => rw [walk]; simp [more,ih]

private theorem insert (s : State) (xs : List Nat) (i : Nat) :
    let t := xs.foldl State.discover s
    (t.seen.testBit i ↔ s.seen.testBit i ∨ i ∈ xs) ∧
    (t.pending.testBit i ↔ s.pending.testBit i ∨ i ∈ xs ∧ ¬s.seen.testBit i) := by
  induction xs generalizing s with
  | nil => simp
  | cons j xs ih =>
    simp only [List.foldl_cons,(ih (s.discover j)).1,(ih (s.discover j)).2,List.mem_cons]
    by_cases eq : i = j <;> by_cases known : s.seen.testBit j <;>
      simp only [State.discover,known,Bool.false_eq_true,↓reduceIte,Bits.addBit] <;> simp_all

private structure Frontier (ps : Links) (seed : Nat) (done : List Nat) (s : State) : Prop where
  once : done.Nodup
  seen : ∀ i, s.seen.testBit i ↔ i ∈ done ∨ s.pending.testBit i
  fresh : ∀ i, s.pending.testBit i → i ∉ done
  roots : Subset seed s.seen
  reached : ∀ i, s.seen.testBit i → Reaches ps seed i
  closed : ∀ i ∈ done, ∀ j ∈ neighbors ps i, s.seen.testBit j

private theorem start : Frontier ps seed [] ⟨seed,seed⟩ :=
  ⟨by simp,by simp,by simp,Subset.refl _,fun _ => Reaches.root,by simp⟩

private theorem Frontier.advance (h : Frontier ps seed done s) (nz : s.pending ≠ 0) :
    Frontier ps seed ((lowest s.pending).log2 :: done) (s.advance ps) := by
  let i := (lowest s.pending).log2
  have hi : s.pending.testBit i := (Bits.pop nz).present
  have used := (h.seen i).mpr (.inr hi)
  have seen (j) : (s.advance ps).seen.testBit j ↔ s.seen.testBit j ∨ j ∈ neighbors ps i :=
    (insert _ _ _).1
  have pending (j) : (s.advance ps).pending.testBit j ↔
      (s.pending.testBit j ∧ j ≠ i) ∨ (j ∈ neighbors ps i ∧ ¬s.seen.testBit j) := by
    unfold State.advance
    rw [(insert _ _ _).2,(Bits.pop nz).rest]
  change Frontier ps seed (i :: done) _
  refine ⟨List.nodup_cons.mpr ⟨h.fresh i hi,h.once⟩,?_,?_,fun j e => (seen j).mpr (.inl (h.roots j e)),?_,?_⟩
  · intro j
    rw [seen,pending,List.mem_cons]
    by_cases eq : j = i
    · simp [eq,used]
    rw [h.seen j]
    by_cases old : j ∈ done <;> by_cases wait : s.pending.testBit j <;> simp [old,wait,eq]
  · intro j wait mem
    rcases (pending j).mp wait with ⟨prev,ne⟩|⟨_,miss⟩
    · exact h.fresh j prev ((List.mem_cons.mp mem).resolve_left ne)
    rcases List.mem_cons.mp mem with same|prev
    · exact miss (same ▸ used)
    exact miss ((h.seen j).mpr (.inl prev))
  · intro j found
    exact ((seen j).mp found).elim (h.reached j) (Reaches.step (h.reached i used))
  · intro j src k dst
    apply (seen k).mpr
    rcases List.mem_cons.mp src with eq|old
    · exact .inr (eq ▸ dst)
    exact .inl (h.closed j old k dst)

structure Census (ps : Links) (seed : Nat) (visited : List Nat) (bits : Nat) : Prop where
  once : visited.Nodup
  visited : ∀ i, i ∈ visited ↔ bits.testBit i
  reaches : ∀ i, bits.testBit i ↔ Reaches ps seed i

private theorem Frontier.finish (h : Frontier ps seed done s) (end_ : s.pending = 0) :
    Census ps seed done s.seen := by
  have mem (i) : i ∈ done ↔ s.seen.testBit i := by simpa [end_] using (h.seen i).symm
  refine ⟨h.once,mem,fun i => ⟨h.reached i,fun reach => ?_⟩⟩
  induction reach with
  | root e => exact h.roots _ e
  | step _ e ih => exact h.closed _ ((mem _).mpr ih) _ e

private theorem Frontier.length (h : Frontier ps seed done s) (bounded : ∀ i, Reaches ps seed i → i < n) :
    done.length ≤ n := by
  simpa using Worklist.within (f := fun _ => 1) (ys := List.range n) h.once
    (fun i mem _ => List.mem_range.mpr (bounded i (h.reached i ((h.seen i).mpr (.inl mem)))))

private theorem stop (bounded : ∀ i, Reaches ps seed i → i < n) (h : Frontier ps seed done s) :
    ∃ xs out, Run ps s xs out ∧ Census ps seed (xs.reverse ++ done) out := by
  by_cases nz : s.pending = 0
  · exact ⟨[],_,.done nz,h.finish nz⟩
  have next := h.advance nz
  have cap := next.length bounded
  obtain ⟨xs,out,path,c⟩ := stop bounded next
  exact ⟨_,out,.pop nz path,by simpa using c⟩
termination_by n - done.length
decreasing_by simp only [List.length_cons] at *; omega

theorem traversal (ps : Links) (seed : Nat) :
    ∃ xs, Run ps ⟨seed,seed⟩ xs (close ps seed) ∧ Census ps seed xs (close ps seed) := by
  obtain ⟨n,h⟩ := finite ps seed
  obtain ⟨xs,out,run,c⟩ := stop h start
  simp only [List.append_nil] at c
  rw [close,run.result]
  exact ⟨xs,run,(List.reverse_perm xs).nodup_iff.mp c.once,by simpa using c.visited,c.reaches⟩

theorem close_iff : (close ps seed).testBit i ↔ Reaches ps seed i :=
  (traversal ps seed).choose_spec.2.reaches i

theorem inside (roots : Inside n seed) (targets : Targets n ps) : Inside n (close ps seed) :=
  fun _ hit => (close_iff.mp hit).bound roots targets

theorem monotone (sub : Subset x y) : Subset (close ps x) (close ps y) := by
  intro i hit
  rw [close_iff] at hit ⊢
  induction hit with
  | root hi => exact .root (sub _ hi)
  | step _ edge ih => exact .step ih edge

theorem least (roots : Subset seed x) (closed : ∀ i, x.testBit i → ∀ j ∈ neighbors ps i, x.testBit j) :
    Subset (close ps seed) x := by
  intro i hit
  rw [close_iff] at hit
  induction hit with
  | root hi => exact roots _ hi
  | step _ edge ih => exact closed _ ih _ edge

/-- Resume with a closed subset of the seed already seen. The full
    census includes those earlier visits exactly once. -/
theorem resume (sub : Subset known seed)
    (closed : ∀ i, known.testBit i → ∀ j ∈ neighbors ps i, known.testBit j) :
    ∃ xs done, Run ps ⟨seed,seed ^^^ known⟩ xs (close ps seed) ∧
      Census ps seed (xs.reverse ++ done) (close ps seed) ∧ Census ps known done known := by
  have self : close ps known = known :=
    (least (Subset.refl _) closed).eq (fun _ hit => close_iff.mpr (.root hit))
  obtain ⟨done,_,h⟩ := traversal ps known
  rw [self] at h
  have start : Frontier ps seed done ⟨seed,seed ^^^ known⟩ := by
    refine ⟨h.once,?_,?_,Subset.refl _,fun _ => Reaches.root,?_⟩
    · intro i
      rw [h.visited]
      by_cases e : known.testBit i
      · simp [e,sub i e]
      · simp [Nat.testBit_xor,e]
    · intro i e mem
      have prior := (h.visited i).mp mem
      simp [Nat.testBit_xor,prior,sub i prior] at e
    · exact fun i hit j link => sub j (closed i ((h.visited i).mp hit) j link)
  obtain ⟨n,bound⟩ := finite ps seed
  obtain ⟨xs,out,run,c⟩ := stop bound start
  have eq : out = close ps seed := Subset.eq
    (fun _ e => close_iff.mpr ((c.reaches _).mp e)) (fun _ e => (c.reaches _).mpr (close_iff.mp e))
  subst out
  exact ⟨xs,done,run,c,h⟩

/-- Each occurrence of a link incurs one membership test, including
    duplicates and back edges. -/
def tests (ps : Links) := weight (fun i => (neighbors ps i).length)

def links (ps : Links) := tests ps (List.range ps.size)

theorem Census.tests_le (c : Census ps seed xs bits) : tests ps xs ≤ links ps := by
  apply Worklist.within c.once
  intro i _ nonzero
  by_cases ok : i < ps.size
  · exact List.mem_range.mpr ok
  simp [neighbors,getElem?_neg ps i ok] at nonzero

theorem Census.cost (c : Census ps seed xs bits) (b : Inside width bits) (charge : Nat → Nat) :
    weight charge xs = weight charge ((List.range width).filter bits.testBit) := by
  have both (i) : i ∈ xs ↔ i ∈ (List.range width).filter bits.testBit := by
    simp only [List.mem_filter,List.mem_range,c.visited]
    exact ⟨fun hi => ⟨b _ hi,hi⟩,And.right⟩
  exact Nat.le_antisymm (Worklist.within c.once (fun i hi _ => (both i).mp hi))
    (Worklist.within (List.Pairwise.filter _ List.nodup_range) (fun i hi _ => (both i).mpr hi))

/-- The trace contains one expansion per bit in the result, and at most
    one test per stored link. The per-index budget counts graph vertices,
    independently of the number of possible masks. -/
theorem measured (roots : Inside width seed) (targets : Targets width ps) :
    ∃ xs, Run ps ⟨seed,seed⟩ xs (close ps seed) ∧ Census ps seed xs (close ps seed) ∧
      xs.length = Bits.count width (close ps seed) ∧ xs.length ≤ width ∧ tests ps xs ≤ links ps := by
  obtain ⟨xs,run,exact_⟩ := traversal ps seed
  have len : xs.length = Bits.count width (close ps seed) := by
    simpa [Bits.count,List.countP_eq_length_filter] using exact_.cost (inside roots targets) (fun _ => 1)
  exact ⟨xs,run,exact_,len,len ▸ Bits.count_le width _,exact_.tests_le⟩

end ViveProofs.Cost.BitClosure
