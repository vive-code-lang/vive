-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal.Stores.Selection

/-! Combine completed traversals of adjacent physical windows. The
    starts of the intervals in time can differ, and several intervals
    can belong to one worker. A matching chunk plan gives the precise
    fork constructor of `ScopedTraversal.Visits`. -/
namespace ViveProofs.Traversal.Stores
open Vive.Core Reference Interleaving
open ViveProofs.Concurrency.Routing
open Scheduler (Task World)
open Vive.Memory (Interleave)
open Vive.ScopedTraversal (Visits chunkCount cut)
open Vive.Runtime.Service (RunOptions)

inductive Windows where
  | part (v : ByteView) (b : UInt8) (first count : Nat)
  | split (left right : Windows)

def Windows.size : Windows → Nat
  | .part _ _ _ n => n
  | .split l r => l.size + r.size

def Windows.records : Windows → List Write
  | .part v b first n => expected v b first (first+n)
  | .split l r => l.records ++ r.records

/-- Empty windows in Reference keep the address of the original
    allocation. Adjacency is only meaningful for nonempty parts. -/
def Windows.covers (region base : Nat) : Windows → Prop
  | .part v _ first n => v.region = region ∧ (n ≠ 0 → v.start + first = base)
  | .split l r => l.covers region base ∧ r.covers region (base+l.size)

def Windows.planned (width : Nat) : Windows → Prop
  | .part .. => True
  | .split l r =>
    2 ≤ chunkCount (l.size+r.size) width ∧ cut (l.size+r.size) width = l.size ∧
      l.planned width ∧ r.planned width

theorem Windows.addresses {windows : Windows} (fit : windows.covers region base) :
    windows.records.map Write.address = List.range' base windows.size := by
  induction windows generalizing base with
  | part v b first n =>
    by_cases empty : n = 0
    · simp [records,empty,size]
    · simp only [records,expected,List.map_map,Nat.add_sub_cancel_left,size]
      change (List.range' first n).map (v.start + ·) = List.range' base n
      rw [List.map_add_range',fit.2 empty]
  | split l r il ir =>
    simp only [records,size,List.map_append,il fit.1,ir fit.2,List.range'_append_1]

theorem Windows.values {windows : Windows} (fit : windows.covers region base) (mem : x ∈ windows.records) :
    x.region = region ∧ x.after = x.value := by
  induction windows generalizing base with
  | part v b first n =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨fit.1,rfl⟩
  | split l r il ir =>
    exact (List.mem_append.mp mem).elim (il fit.1) (ir fit.2)

private theorem bound {windows : Windows} (fit : windows.covers region base) (mem : x ∈ windows.records) :
    base ≤ x.address ∧ x.address < base + windows.size := by
  have hit := List.mem_map_of_mem (f := Write.address) mem
  rw [Windows.addresses fit,List.mem_range'] at hit
  obtain ⟨_,_,_⟩ := hit
  omega

private theorem order (h : Interleave xs ys zs) : zs.Perm (xs++ys) := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact ih.cons _
  | right _ ih => exact (ih.cons _).trans List.perm_middle.symm

private theorem indices (h : Interleave xs ys zs) : Interleave (xs.map Write.address) (ys.map Write.address) (zs.map Write.address) := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- Locations in the actual trace and the bytes demanded by the
    partition in logical order. -/
structure Observed (full : Tape) (windows : Windows) (base : Nat) (picked : Tape) : Prop where
  selection : Selection full picked
  writes : (decode picked).Perm windows.records
  visits : ∀ width, windows.planned width → Visits width base windows.size ((decode picked).map Write.address)

theorem Observed.part (fit : (Windows.part v b i n).covers region base) (sel : Selection full picked)
    (writes : decode picked = expected v b i (i+n)) : Observed full (.part v b i n) base picked := by
  refine ⟨sel,writes ▸ List.Perm.refl _,?_⟩
  intro width _
  rw [writes,←Windows.records,Windows.addresses fit,List.range'_eq_map_range]
  exact .serial _ _

theorem Observed.split (fit : (Windows.split a b).covers region base)
    (left : Observed full a base xs) (right : Observed full b (base+a.size) ys) :
    Observed full (.split a b) base (merge xs ys) := by
  obtain ⟨sel,interleaved⟩ := left.selection.combine right.selection (by
    intro x h g
    have before := bound fit.1 (left.writes.mem_iff.mp h)
    have after := bound fit.2 (right.writes.mem_iff.mp g)
    omega)
  refine ⟨sel,(order interleaved).trans (left.writes.append right.writes),?_⟩
  rintro width ⟨can,mid,layoutL,layoutR⟩
  have ls := left.visits width layoutL
  have rs := right.visits width layoutR
  exact .fork can (by simpa only [Windows.size,mid] using ls)
    (by simpa only [Windows.size,mid,Vive.ScopedTraversal.indexWith,Nat.add_sub_cancel_left] using rs) (indices interleaved)

theorem Observed.addresses (obs : Observed full windows base picked) (fit : windows.covers region base) :
    ((decode picked).map Write.address).Perm (List.range' base windows.size) :=
  (Windows.addresses fit) ▸ obs.writes.map Write.address

/-- If the partition accounts for the entire store count, the full
    recording contains precisely the admitted writes. -/
theorem Observed.complete (obs : Observed full windows base picked) (fit : windows.covers region base)
    (count : (decode full).length ≤ windows.size) : decode picked = decode full := by
  have eq := (obs.addresses fit).length_eq
  simp only [List.length_map,List.length_range'] at eq
  exact obs.selection.sublist.eq_of_length_le (eq.symm ▸ count)

def Windows.backed (m : Memory) : Windows → Prop
  | .part v .. => valid m v
  | .split l r => l.backed m ∧ r.backed m

def Windows.stable (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World) : Windows → Prop
  | .part v .. => Preserved p cfg policy v t w
  | .split l r => l.stable p cfg policy t w ∧ r.stable p cfg policy t w

theorem Windows.rooted {windows : Windows} {scope : Hosted.Certificate source p name} {w : World}
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (rights : Hosted.permissions p scope.frame.names) (fit : windows.backed w.memory) :
    windows.stable p cfg policy (Execution.start scope.proc args banks) w := by
  induction windows with
  | part => exact Stores.rooted (scope := scope) typed rights fit
  | split _ _ il ir => exact ⟨il fit.1,ir fit.2⟩

def Arrived (v : ByteView) (b : UInt8) (i count : Nat) (t : Task) :=
  ∃ (q : CheckedProc) (head : Nat) (loop : Loop q head), ∃ path a,
    subtree path t = some (.active a) ∧ Point loop v b (i+count) a i false

/-- A leaf can start at any observed worker guard in the recorded
    schedule. The remaining schedule can include further launches. -/
def Windows.started (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (w : World)
    (ticks : List Nat) : Windows → Prop
  | .part v b i count =>
      ∃ start tail u z, ticks = start ++ tail ∧ Schedule.run p cfg policy t w start = .ok (u,z) ∧ Arrived v b i count u
  | .split l r => l.started p cfg policy t w ticks ∧ r.started p cfg policy t w ticks

/-- On a successful return, every part that started has exhausted
    its interval. The selected writes retain their original event
    positions when the individual parts are combined. -/
theorem Windows.observed {windows : Windows} (stable : windows.stable p cfg policy t w) (started : windows.started p cfg policy t w ticks)
    (fit : windows.covers region base) (ran : Schedule.run p cfg policy t w ticks = .ok (.returned result_ hs bs,z)) :
    ∃ picked, Observed (tape p cfg policy t w ticks) windows base picked := by
  induction windows generalizing base with
  | part v b i n =>
    obtain ⟨start,tail,u,m,split,entered,q,hd,loop,path,a,at_,point⟩ := started
    change Preserved p cfg policy v t w at stable
    rw [split,Schedule.run_append,entered] at ran
    obtain ⟨during,rest,_,_,eq,span⟩ := point.completed (stable.after entered) at_ ran
    have parts : ticks = start ++ during ++ rest := by rw [split,eq,List.append_assoc]
    obtain ⟨origin,seen⟩ := span.select entered parts
    exact ⟨_,.part fit origin seen⟩
  | split l r il ir =>
    obtain ⟨xs,left⟩ := il stable.1 started.1 fit.1
    obtain ⟨ys,right⟩ := ir stable.2 started.2 fit.2
    exact ⟨_,.split fit left right⟩

end ViveProofs.Traversal.Stores
