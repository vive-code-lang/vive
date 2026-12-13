-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Workers.Pivot
import ViveProofs.Libraries.IndexedSort.Model.Partition
import ViveProofs.Libraries.IndexedSort.Mutable

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Mutable

-- The byte view computes a pivot in the first five instructions. The
-- resident worker receives the chosen pivot between the end and outputs.
def Receiver.partitionStart : Receiver → Nat
  | .view => 5
  | .slice .. => 0

def Receiver.pivotSlot : Receiver → Nat
  | .view => 5
  | .slice .. => 6

def Receiver.splitSlot : Receiver → Nat
  | .view => 3
  | .slice .. => 7

structure PartitionLayout (p : Checked) (row : Receiver) where
  target : Target p
  cmp : Target p
  move : Target p
  site (i : Nat) : target.proc.code[row.partitionStart+i]? =
    (partitionTail row.inputs row.storage row.pivotSlot row.splitSlot row.partitionStart move.name cmp.name)[i]?

namespace Partition

variable {α σ : Type} {row : Receiver}

def args (row : Receiver) (v : Range α σ) (xs : σ) (pivot lo hi : Nat) (bounds : Option (Nat × Nat)) : Slots :=
  let left := bounds.bind fun lr => reg (v.pos lr.1)
  let right := bounds.bind fun lr => reg (v.pos lr.2)
  let tail := match row with
    | .view => #[reg (v.pos lo), reg (v.pos hi), left, right]
    | .slice .. => #[reg (v.pos lo), reg (v.pos hi), reg (v.pos pivot), left, right]
  row.args (v.root xs) ++ tail

def result (row : Receiver) (v : Range α σ) (pivot lo hi : Nat) (key : α) (xs : σ) : Post := fun ok out after =>
  ∃ ys b, ok = b.isSome ∧ out = args row v ys pivot lo hi b ∧ after = v.mem ys ∧
    v.ready ys ∧ Edits lo hi (v.read xs) (v.read ys) ∧
    match b with
    | none => v.mayRefuse
    | some (l,r) => Split v.order key lo l r hi (v.read ys)

abbrev PC (g : PartitionLayout p row) (pol : RunPolicy) (pc : Nat) :=
  At p pol g.target.proc 15 (row.partitionStart+pc)

def entry (row : Receiver) (v : Range α σ) (xs : σ) (pivot lo last : Nat) (s : Bank) :=
  let s := (row.bank (v.root xs) s).set row.size (reg (v.pos lo))
  let s := (s.set (row.size+1) (reg (v.pos (last+1)))).set row.pivotSlot (reg (v.pos pivot))
  ((s.set row.splitSlot none).set (row.splitSlot+1) none).set 12 none

private def scan (row : Receiver) (v : Range α σ) (xs : σ) (pivot lo l k last : Nat) (s : Bank) :=
  let s := (entry row v xs pivot lo last s).set (row.size+5) (reg (v.pos last))
  (s.set 10 (reg (v.pos l))).set 11 (reg (v.pos k))

private def group (row : Receiver) (v : Range α σ) (xs : σ) (pivot lo l r k last : Nat) (s : Bank) :=
  (scan row v xs pivot lo l k last s).set 14 (reg (v.pos r))

section

variable {m t : σ} {pivot : Nat} {v : Range α σ} {g : PartitionLayout p row} {lo hi k last l r : Nat} {s : Bank} {key : α}

theorem refused (g : PartitionLayout p row) (ready : v.ready t) (deny : v.mayRefuse)
    (held : Prefix (args row v t pivot lo hi none) (packed 15 s)) :
    PC g pol 33 (v.mem t) s (result row v pivot lo hi key t) :=
  At.finish (g.site 33) (args row v t pivot lo hi none) held ⟨t,none,rfl,rfl,rfl,ready,.same,deny⟩

theorem before (h : PC g pol pc (v.mem t) s (result row v pivot lo hi key t)) (e : Edits lo hi (v.read m) (v.read t)) :
    PC g pol pc (v.mem t) s (result row v pivot lo hi key m) := by
  apply h.weaken
  rintro tag out after ⟨ys,b,eq,fields,mem,live,steps,split⟩
  exact ⟨ys,b,eq,fields,mem,live,e.trans steps,split⟩

theorem one (h : v.read t = swap (v.read m) i j) (a : Within lo hi i) (b : Within lo hi j) :
    Edits lo hi (v.read m) (v.read t) := h ▸ Edits.one a b

variable (g : PartitionLayout p row) (a : Access v row g.cmp g.move pol) (limit : last < v.n)

include a limit in
theorem finish (ready : v.ready m) (front : Front v.order key lo l r last last (v.read m)) (b : Bank) :
    PC g pol 29 (v.mem m) (group row v m pivot lo l r last last b) (result row v pivot lo (last+1) key m) := by
  have start := front.start
  have gap := front.gap
  have seen := front.seen
  refine a.exchange (g.site 29) ready (i := r) (by omega) limit slots_rfl (fun _ => slots_rfl) ?_ ?_
  · intro t live same
    refine At.set (g.site 30) (v.pos l).toUInt64 slots_rfl ?_
    refine At.bin (g.site 31) (v.after r) slots_rfl ?_
    exact At.finish (g.site 32) (args row v t pivot lo (last+1) (some (l,r+1))) slots_rfl
      ⟨t,some (l,r+1),rfl,rfl,rfl,live,one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩,same ▸ front.finish⟩
  · intro deny
    exact refused g ready deny slots_rfl

end

section

private def Next (g : PartitionLayout p row) (pol : RunPolicy) (v : Range α σ) (key : α) (pivot lo k last : Nat) :=
  ∀ l r m, v.ready m → Front v.order key lo l r (k+1) last (v.read m) → ∀ b,
    PC g pol 17 (v.mem m) (group row v m pivot lo l r (k+1) last b) (result row v pivot lo (last+1) key m)

private def tested (row : Receiver) (v : Range α σ) (m : σ) (pivot lo l r k last : Nat) (rank : UInt64) (b : Bank) :=
  (group row v m pivot lo l r k last b).put 12 rank

variable {m t : σ} {pivot : Nat} {v : Range α σ} {key : α} {lo l r k last : Nat}
  (g : PartitionLayout p row) (a : Access v row g.cmp g.move pol) (limit : last < v.n)

private theorem advance (more : Next g pol v key pivot lo k last) (ready : v.ready m)
    (placed : Front v.order key lo l r (k+1) last (v.read m)) (rank : UInt64) (b : Bank) :
    PC g pol 25 (v.mem m) (tested row v m pivot lo l r k last rank b) (result row v pivot lo (last+1) key m) := by
  refine At.drop (g.site 25) rank slots_rfl ?_
  refine At.bin (g.site 26) (v.after k) slots_rfl (At.jump (g.site 27) ?_)
  exact At.rebase (more l r m ready placed) slots_rfl

include a limit in
private theorem insert (more : Next g pol v key pivot lo k last) (ready : v.ready m)
    (front : Front v.order key lo l r k last (v.read m)) (inside : k < last)
    (rank : UInt64) (cmp : Three v.order (v.read m k) key rank) (smaller : rank ≠ 2) (b : Bank) :
    PC g pol 20 (v.mem m) (tested row v m pivot lo l r k last rank b) (result row v pivot lo (last+1) key m) := by
  have low := front.start
  have mid := front.gap
  have scan := front.seen
  have ihL : Within lo (last+1) l := ⟨by omega,by omega⟩
  have ihR : Within lo (last+1) r := ⟨by omega,by omega⟩
  have ihK : Within lo (last+1) k := ⟨by omega,by omega⟩
  refine a.exchange (g.site 20) ready (i := r) (j := k) (by omega) (by omega) slots_rfl (fun _ => slots_rfl) ?_ ?_
  rotate_left
  · exact fun deny => refused g ready deny slots_rfl
  intro u valid first
  refine before ?_ (one first ihR ihK)
  refine At.eq (g.site 21) rank slots_rfl ?_ ?_
  · intro same
    obtain ⟨le,ge⟩ := cmp.equal same
    have placed : Front v.order key lo l (r+1) (k+1) last (v.read u) := first ▸ front.middle inside le ge
    refine At.bin (g.site 24) (v.after r) slots_rfl ?_
    exact At.rebase (advance g more valid placed rank) slots_rfl
  · intro _
    refine a.exchange (g.site 22) valid (i := l) (j := r) (by omega) (by omega) slots_rfl (fun _ => slots_rfl) ?_ ?_
    · intro t live second
      have placed : Front v.order key lo (l+1) (r+1) (k+1) last (v.read t) := by
        rw [second,first]
        exact front.low inside (cmp.left smaller)
      refine before ?_ (one second ihL ihR)
      refine At.bin (g.site 23) (v.after l) slots_rfl ?_
      refine At.bin (g.site 24) (v.after r) slots_rfl ?_
      exact At.rebase (advance g more live placed rank) slots_rfl
    · exact fun deny => refused g valid deny slots_rfl

include a limit in
/-- The middle and upper regions grow until the scan reaches the pivot. -/
theorem middle {k l r : Nat} {m : σ} (ready : v.ready m)
    (front : Front v.order key lo l r k last (v.read m)) (b : Bank) :
    PC g pol 17 (v.mem m) (group row v m pivot lo l r k last b) (result row v pivot lo (last+1) key m) := by
  have hi := front.limit
  refine At.lt (g.site 17) (v.bound (i := k) (by omega)) (v.bound (i := last) (by omega))
    slots_rfl slots_rfl ?_ ?_
  · intro range
    have inside : k < last := by unfold Range.pos at range; omega
    have more : Next g pol v key pivot lo k last := fun _ _ _ => middle
    refine a.compare (g.site 18) ready (i := k) (by omega) limit slots_rfl (fun _ => slots_rfl) ?_ ?_
    · intro rank cmp
      rw [front.atLast] at cmp
      refine At.eq (g.site 19) rank slots_rfl ?_ ?_
      · intro greater
        exact advance g more ready (front.high inside (cmp.upper greater)) rank b
      · intro smaller
        exact insert g a limit more ready front inside rank cmp smaller b
    · exact fun deny => refused g ready deny slots_rfl
  · intro ended
    have eq : k = last := by unfold Range.pos at ended; omega
    subst k
    exact finish g a limit ready front b
termination_by last-k
decreasing_by omega

end

section

private def Following (g : PartitionLayout p row) (pol : RunPolicy) (v : Range α σ) (key : α) (pivot lo k last : Nat) :=
  ∀ l m, v.ready m → Front v.order key lo l l (k+1) last (v.read m) → ∀ b,
    PC g pol 4 (v.mem m) (scan row v m pivot lo l (k+1) last b) (result row v pivot lo (last+1) key m)

variable {m t : σ} {pivot : Nat} {v : Range α σ} {key : α} {lo l k last : Nat}
  (g : PartitionLayout p row) (a : Access v row g.cmp g.move pol) (limit : last < v.n)

include a limit in
private theorem divide (more : Following g pol v key pivot lo k last) (ready : v.ready m)
    (front : Front v.order key lo l l k last (v.read m)) (inside : k < last)
    (rank : UInt64) (cmp : Three v.order (v.read m k) key rank) (b : Bank) :
    PC g pol 7 (v.mem m) ((scan row v m pivot lo l k last b).put 12 rank) (result row v pivot lo (last+1) key m) := by
  have low := front.start
  have seen := front.seen
  refine a.exchange (g.site 7) ready (i := l) (j := k) (by omega) (by omega) slots_rfl (fun _ => slots_rfl) ?_ ?_
  rotate_left
  · exact fun deny => refused g ready deny slots_rfl
  intro t live same
  refine before ?_ (one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  refine At.selectEq (g.site 8) rank 1 0 slots_rfl slots_rfl slots_rfl ?_ ?_
  · intro lt
    refine At.drop (g.site 9) rank slots_rfl ?_
    refine At.bin (g.site 10) (v.after l) slots_rfl ?_
    refine At.bin (g.site 11) (v.after k) slots_rfl (At.jump (g.site 12) ?_)
    exact At.rebase (more (l+1) t live (same ▸ front.lowSwap inside (cmp.lower lt))) slots_rfl
  · intro high
    refine At.drop (g.site 9) rank slots_rfl ?_
    refine At.bin (g.site 10) (UInt64.add_zero (v.pos l).toUInt64) slots_rfl ?_
    refine At.bin (g.site 11) (v.after k) slots_rfl (At.jump (g.site 12) ?_)
    exact At.rebase (more l t live (same ▸ front.highSwap inside (cmp.right high))) slots_rfl

include a limit in
private theorem enterMiddle (ready : v.ready m) (front : Front v.order key lo l l k last (v.read m))
    (inside : k < last) (eq : v.order.le (v.read m k) key ∧ v.order.le key (v.read m k)) (b : Bank) :
    PC g pol 14 (v.mem m) (scan row v m pivot lo l k last b) (result row v pivot lo (last+1) key m) := by
  have low := front.start
  have seen := front.seen
  refine a.exchange (g.site 14) ready (i := l) (j := k) (by omega) (by omega) slots_rfl (fun _ => slots_rfl) ?_ ?_
  · intro t live same
    refine before ?_ (one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
    refine At.bin (g.site 15) (v.after l) slots_rfl ?_
    refine At.bin (g.site 16) (v.after k) slots_rfl ?_
    exact At.rebase (middle g a limit live (same ▸ front.middle inside eq.1 eq.2)) slots_rfl
  · exact fun deny => refused g ready deny slots_rfl

include a limit in
/-- The initial pass needs only two frontiers until it first encounters
    an element equal to the pivot. -/
theorem start {k l : Nat} {m : σ} (ready : v.ready m)
    (front : Front v.order key lo l l k last (v.read m)) (b : Bank) :
    PC g pol 4 (v.mem m) (scan row v m pivot lo l k last b) (result row v pivot lo (last+1) key m) := by
  have hi := front.limit
  refine At.lt (g.site 4) (v.bound (i := k) (by omega)) (v.bound (i := last) (by omega))
    slots_rfl slots_rfl ?_ ?_
  · intro range
    have inside : k < last := by unfold Range.pos at range; omega
    refine a.compare (g.site 5) ready (i := k) (by omega) limit slots_rfl (fun _ => slots_rfl) ?_ ?_
    · intro rank cmp
      rw [front.atLast] at cmp
      refine At.eq (g.site 6) rank slots_rfl ?_ ?_
      · intro eq
        refine At.drop (g.site 13) rank slots_rfl ?_
        exact At.rebase (enterMiddle g a limit ready front inside (cmp.equal eq)) slots_rfl
      · intro _
        exact divide g a limit (fun _ _ => start) ready front inside rank cmp b
    · exact fun deny => refused g ready deny slots_rfl
  · intro ended
    have eq : k = last := by unfold Range.pos at ended; omega
    subst k
    refine At.set (g.site 28) (v.pos l).toUInt64 slots_rfl ?_
    exact finish g a limit ready front b
termination_by last-k
decreasing_by omega

end

section

variable {m t : σ} {pivot : Nat} {v : Range α σ} (g : PartitionLayout p row) (a : Access v row g.cmp g.move pol)

include a in
theorem place (ready : v.ready m) (limit : last < v.n)
    (range : Within lo (last+1) pivot) (b : Bank) :
    PC g pol 0 (v.mem m) (entry row v m pivot lo last b) (result row v pivot lo (last+1) (v.read m pivot) m) := by
  have low := range.1
  have high := range.2
  refine At.bin (g.site 0) (v.prior last) slots_rfl ?_
  refine a.exchange (g.site 1) ready (i := pivot) (by omega) limit slots_rfl (fun _ => slots_rfl) ?_ ?_
  · intro t live same
    refine before ?_ (one same range ⟨by omega,by omega⟩)
    refine At.set (g.site 2) (v.pos lo).toUInt64 slots_rfl ?_
    refine At.set (g.site 3) (v.pos lo).toUInt64 slots_rfl ?_
    have front : Front v.order (v.read m pivot) lo lo lo lo last (v.read t) := by
      have eq : v.read t last = v.read m pivot := by rw [same,swap_right]
      rw [←eq]
      exact Front.empty (by omega)
    exact At.rebase (start g a limit live front) slots_rfl
  · exact fun deny => refused g ready deny slots_rfl

end

end Partition
end Mutable

namespace Partition

def args (v : View α) (lo hi : Nat) (bounds : Option (Nat × Nat)) : Slots :=
  #[v.slot,reg (v.pos lo),reg (v.pos hi),bounds.bind fun lr => reg (v.pos lr.1),bounds.bind fun lr => reg (v.pos lr.2)]

def result (v : View α) (lo hi : Nat) (key : α) (before : Memory) : Post := fun ok out after =>
  ∃ b, ok = b.isSome ∧ out = args v lo hi b ∧ v.ready after ∧ Edits lo hi (v.read before) (v.read after) ∧
    match b with
    | none => v.mayRefuse
    | some (l,r) => Split v.order key lo l r hi (v.read after)

abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.partition.proc 15

def entry (v : View α) (lo last : Nat) (s : Bank) :=
  ((((s.set 0 v.slot).set 1 (reg (v.pos lo))).set 2 (reg (v.pos (last+1)))).set 3 none).set 4 none

def midpoint (lo hi : Nat) := lo+(hi-lo)/2

def report (v : View α) (lo hi : Nat) (m : Memory) : Post := fun ok out t =>
  ∃ pivot, (ok = true → Pivot.Median v.order (v.read m) lo (midpoint lo hi) (hi-1) pivot) ∧
    result v lo hi (v.read m pivot) m ok out t

private def layout (g : Kernel p q) : Mutable.PartitionLayout p .view where
  target := g.h.partition
  cmp := g.h.cmp
  move := g.h.swapAt
  site i := by
    rw [g.partition.site]
    change (partitionCode g.h)[5+i]? = _
    rw [Nat.add_comm 5 i]
    rfl

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v)

include a in
theorem run (ready : v.ready m) (limit : hi ≤ v.n) (inside : lo < hi) :
    Produces p pol (Machine.frame g.h.partition.proc (args v lo hi none)) m (report v lo hi m) := by
  cases hi with
  | zero => contradiction
  | succ last =>
    let mid := midpoint lo (last+1)
    have size := v.sized
    have center : lo ≤ mid ∧ mid ≤ last := by dsimp [mid,midpoint]; omega
    have valid : last < v.n := by omega
    refine Produces.start g.partition (n := 15) (s := entry v lo last Bank.empty) ?_ rfl
    refine At.bin (g.partition.site 0) (v.prior last) rfl ?_
    refine At.bin (g.partition.site 1) (v.span (Nat.le_of_lt inside)) rfl ?_
    refine At.bin (g.partition.site 2) (half (j := last+1-lo) (by omega)) rfl ?_
    refine At.bin (g.partition.site 3) (v.advance lo ((last+1-lo)/2)) rfl ?_
    obtain ⟨fuel,_,_,_,call_,idx,rfl,rfl,rfl,median⟩ :=
      Pivot.run (x := lo) (y := mid) g a ready valid (by omega) (by omega)
    refine At.call g.h.pivot (g.partition.site 4) (fun b => b.set 5 (idx.bind fun j => reg (v.pos j)))
      call_ rfl (restore_set rfl) ?_
    cases idx with
    | none =>
      exact At.finish (g.partition.site 38) (args v lo (last+1) none) rfl ⟨lo,by simp,none,rfl,rfl,ready,.same,median⟩
    | some which =>
      have mem := median.member
      have range : Within lo (last+1) which := ⟨by omega,by omega⟩
      have tail := Mutable.Partition.place (v := v.mutable) (layout g) a.mutable ready valid range
      apply At.weaken (At.rebase tail rfl)
      rintro ok out t ⟨ys,b,eq,fields,rfl,live,edits,split⟩
      exact ⟨which,fun _ => median,b,eq,fields,live,edits,split⟩

end Partition

end ViveProofs.Libraries.IndexedSort
