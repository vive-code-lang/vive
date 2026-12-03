-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Workers.Pivot
import ViveProofs.Libraries.IndexedSort.Model.Partition

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Partition

def args (v : View α) (lo hi : Nat) (bounds : Option (Nat × Nat)) : Slots :=
  #[v.slot,reg (v.pos lo),reg (v.pos hi),bounds.bind fun lr => reg (v.pos lr.1),bounds.bind fun lr => reg (v.pos lr.2)]

def result (v : View α) (lo hi : Nat) (key : α) (before : Memory) : Post := fun ok out after =>
  ∃ b, ok = b.isSome ∧ out = args v lo hi b ∧ v.ready after ∧ Edits lo hi (v.read before) (v.read after) ∧
    match b with
    | none => v.mayRefuse
    | some (l,r) => Split v.order key lo l r hi (v.read after)

abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.partition.proc 17

def entry (v : View α) (lo last : Nat) (s : Bank) :=
  ((((s.set 0 v.slot).set 1 (reg (v.pos lo))).set 2 (reg (v.pos (last+1)))).set 3 none).set 4 none

def scan (v : View α) (lo l k last : Nat) (s : Bank) :=
  ((((entry v lo last s).set 6 (reg (v.pos last))).set 10 (reg (v.pos l))).set 11 (reg (v.pos k))).set 12 none

def group (v : View α) (lo l r k last : Nat) (s : Bank) := (scan v lo l k last s).set 14 (reg (v.pos r))

variable {v : View α} {g : Kernel p q} {lo hi k last l r : Nat} {s : Bank} {key : α}

theorem refused (g : Kernel p q) (ready : v.ready t) (deny : v.mayRefuse)
    (held : Prefix (args v lo hi none) (packed 17 s)) : PC g pol 40 t s (result v lo hi key t) :=
  At.finish (g.partition.site 40) (args v lo hi none) held ⟨none,rfl,rfl,ready,.same,deny⟩

theorem before (h : PC g pol pc t s (result v lo hi key t)) (e : Edits lo hi (v.read m) (v.read t)) :
    PC g pol pc t s (result v lo hi key m) := by
  apply h.weaken
  rintro tag out after ⟨b,eq,fields,live,steps,split⟩
  exact ⟨b,eq,fields,live,e.trans steps,split⟩

theorem one (h : v.read t = swap (v.read m) i j) (a : Within lo hi i) (b : Within lo hi j) :
    Edits lo hi (v.read m) (v.read t) := h ▸ Edits.one a b

variable (g : Kernel p q) (a : Access p pol g.h v) (limit : last < v.n)

include a limit in
theorem finish (ready : v.ready m) (front : Front v.order key lo l r last last (v.read m)) (b : Bank) :
    PC g pol 36 m (group v lo l r last last b) (result v lo (last+1) key m) := by
  have start := front.start
  have gap := front.gap
  have seen := front.seen
  refine a.exchange (g.partition.site 36) ready (i := r) (by omega) limit rfl ?_ ?_
  · intro t live same
    refine At.write (g.partition.site 37) 3 (v.pos l).toUInt64 rfl ?_
    refine At.compute (g.partition.site 38) 4 (v.after r) rfl ?_
    exact At.finish (g.partition.site 39) (args v lo (last+1) (some (l,r+1))) rfl
      ⟨some (l,r+1),rfl,rfl,live,one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩,same ▸ front.finish⟩
  · intro deny
    exact refused g ready deny rfl

end Partition

namespace Partition

private def Next (g : Kernel p q) (pol : RunPolicy) (v : View α) (key : α) (lo k last : Nat) :=
  ∀ l r m, v.ready m → Front v.order key lo l r (k+1) last (v.read m) → ∀ b,
    PC g pol 24 m (group v lo l r (k+1) last b) (result v lo (last+1) key m)

private def tested (v : View α) (lo l r k last : Nat) (rank : UInt64) (b : Bank) :=
  (group v lo l r k last b).put 12 rank

variable {v : View α} {key : α} {lo l r k last : Nat} (g : Kernel p q) (a : Access p pol g.h v)
  (limit : last < v.n)

private theorem advance (more : Next g pol v key lo k last) (ready : v.ready m)
    (placed : Front v.order key lo l r (k+1) last (v.read m)) (rank : UInt64) (b : Bank) :
    PC g pol 32 m (tested v lo l r k last rank b) (result v lo (last+1) key m) := by
  refine At.drop (g.partition.site 32) rank rfl rfl ?_
  refine At.compute (g.partition.site 33) 11 (v.after k) rfl (At.jump (g.partition.site 34) ?_)
  exact At.rebase (more l r m ready placed) rfl

include a limit in
private theorem insert (more : Next g pol v key lo k last) (ready : v.ready m)
    (front : Front v.order key lo l r k last (v.read m)) (inside : k < last)
    (rank : UInt64) (cmp : Three v.order (v.read m k) key rank) (smaller : rank ≠ 2) (b : Bank) :
    PC g pol 27 m (tested v lo l r k last rank b) (result v lo (last+1) key m) := by
  have row := front.start
  have mid := front.gap
  have scan := front.seen
  have ihL : Within lo (last+1) l := ⟨by omega,by omega⟩
  have ihR : Within lo (last+1) r := ⟨by omega,by omega⟩
  have ihK : Within lo (last+1) k := ⟨by omega,by omega⟩
  refine a.exchange (g.partition.site 27) ready (i := r) (j := k) (by omega) (by omega) rfl ?_ ?_
  rotate_left
  · exact fun deny => refused g ready deny rfl
  intro u valid first
  refine before ?_ (one first ihR ihK)
  refine At.eq (g.partition.site 28) rank rfl ?_ ?_
  · intro same
    obtain ⟨le,ge⟩ := cmp.equal same
    have placed : Front v.order key lo l (r+1) (k+1) last (v.read u) := first ▸ front.middle inside le ge
    refine At.compute (g.partition.site 31) 14 (v.after r) rfl ?_
    exact At.rebase (advance g more valid placed rank) rfl
  · intro _
    refine a.exchange (g.partition.site 29) valid (i := l) (j := r) (by omega) (by omega) rfl ?_ ?_
    · intro t live second
      have placed : Front v.order key lo (l+1) (r+1) (k+1) last (v.read t) := by
        rw [second,first]
        exact front.low inside (cmp.left smaller)
      refine before ?_ (one second ihL ihR)
      refine At.compute (g.partition.site 30) 10 (v.after l) rfl ?_
      refine At.compute (g.partition.site 31) 14 (v.after r) rfl ?_
      exact At.rebase (advance g more live placed rank) rfl
    · exact fun deny => refused g valid deny rfl

include a limit in
/-- The middle and upper regions grow until the scan reaches the pivot. -/
theorem middle {k l r : Nat} {m : Memory} (ready : v.ready m)
    (front : Front v.order key lo l r k last (v.read m)) (b : Bank) :
    PC g pol 24 m (group v lo l r k last b) (result v lo (last+1) key m) := by
  have hi := front.limit
  refine At.comparePos v (g.partition.site 24) (i := k) (j := last) (by omega) (by omega) rfl rfl ?_ ?_
  · intro inside
    have more : Next g pol v key lo k last := fun _ _ _ => middle
    refine a.compare (g.partition.site 25) ready (i := k) (by omega) limit rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      change Three _ _ _ _ at cmp
      rw [front.atLast] at cmp
      refine At.eq (g.partition.site 26) rank rfl ?_ ?_
      · intro greater
        exact advance g more ready (front.high inside (cmp.upper greater)) rank b
      · intro smaller
        exact insert g a limit more ready front inside rank cmp smaller b
    · exact fun deny => refused g ready deny rfl
  · intro ended
    have eq : k = last := by omega
    subst k
    exact finish g a limit ready front b
termination_by last-k
decreasing_by omega

end Partition

namespace Partition

private def Following (g : Kernel p q) (pol : RunPolicy) (v : View α) (key : α) (lo k last : Nat) :=
  ∀ l m, v.ready m → Front v.order key lo l l (k+1) last (v.read m) → ∀ b,
    PC g pol 11 m (scan v lo l (k+1) last b) (result v lo (last+1) key m)

variable {v : View α} {key : α} {lo l k last : Nat} (g : Kernel p q) (a : Access p pol g.h v)
  (limit : last < v.n)

include a limit in
private theorem divide (more : Following g pol v key lo k last) (ready : v.ready m)
    (front : Front v.order key lo l l k last (v.read m)) (inside : k < last)
    (rank : UInt64) (cmp : Three v.order (v.read m k) key rank) (b : Bank) :
    PC g pol 14 m ((scan v lo l k last b).put 12 rank) (result v lo (last+1) key m) := by
  have row := front.start
  have seen := front.seen
  refine a.exchange (g.partition.site 14) ready (i := l) (j := k) (by omega) (by omega) rfl ?_ ?_
  rotate_left
  · exact fun deny => refused g ready deny rfl
  intro t live same
  refine before ?_ (one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  refine At.selectEq (g.partition.site 15) rank 1 0 rfl rfl rfl (fun _ => rfl) ?_ ?_
  · intro lt
    refine At.drop (g.partition.site 16) rank rfl rfl ?_
    refine At.compute (g.partition.site 17) 10 (v.after l) rfl ?_
    refine At.compute (g.partition.site 18) 11 (v.after k) rfl (At.jump (g.partition.site 19) ?_)
    exact At.rebase (more (l+1) t live (same ▸ front.lowSwap inside (cmp.lower lt))) rfl
  · intro high
    refine At.drop (g.partition.site 16) rank rfl rfl ?_
    refine At.compute (g.partition.site 17) 10 (UInt64.add_zero (v.pos l).toUInt64) rfl ?_
    refine At.compute (g.partition.site 18) 11 (v.after k) rfl (At.jump (g.partition.site 19) ?_)
    exact At.rebase (more l t live (same ▸ front.highSwap inside (cmp.right high))) rfl

include a limit in
private theorem enterMiddle (ready : v.ready m) (front : Front v.order key lo l l k last (v.read m))
    (inside : k < last) (eq : v.order.le (v.read m k) key ∧ v.order.le key (v.read m k)) (b : Bank) :
    PC g pol 21 m (scan v lo l k last b) (result v lo (last+1) key m) := by
  have row := front.start
  have seen := front.seen
  refine a.exchange (g.partition.site 21) ready (i := l) (j := k) (by omega) (by omega) rfl ?_ ?_
  · intro t live same
    refine before ?_ (one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
    refine At.compute (g.partition.site 22) 14 (v.after l) rfl ?_
    refine At.compute (g.partition.site 23) 11 (v.after k) rfl ?_
    exact At.rebase (middle g a limit live (same ▸ front.middle inside eq.1 eq.2)) rfl
  · exact fun deny => refused g ready deny rfl

include a limit in
/-- The initial pass needs only two frontiers until it first encounters
    an element equal to the pivot. -/
theorem start {k l : Nat} {m : Memory} (ready : v.ready m)
    (front : Front v.order key lo l l k last (v.read m)) (b : Bank) :
    PC g pol 11 m (scan v lo l k last b) (result v lo (last+1) key m) := by
  have hi := front.limit
  refine At.comparePos v (g.partition.site 11) (i := k) (j := last) (by omega) (by omega) rfl rfl ?_ ?_
  · intro inside
    refine a.compare (g.partition.site 12) ready (i := k) (by omega) limit rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      change Three _ _ _ _ at cmp
      rw [front.atLast] at cmp
      refine At.eq (g.partition.site 13) rank rfl ?_ ?_
      · intro eq
        refine At.drop (g.partition.site 20) rank rfl rfl ?_
        exact At.rebase (enterMiddle g a limit ready front inside (cmp.equal eq)) rfl
      · intro _
        exact divide g a limit (fun _ _ => start) ready front inside rank cmp b
    · exact fun deny => refused g ready deny rfl
  · intro finished
    have eq : k = last := by omega
    subst k
    refine At.write (g.partition.site 35) 14 (v.pos l).toUInt64 rfl ?_
    exact finish g a limit ready front b
termination_by last-k
decreasing_by omega

end Partition

namespace Partition

def midpoint (lo hi : Nat) := lo+(hi-lo)/2

def report (v : View α) (lo hi : Nat) (m : Memory) : Post := fun ok out t =>
  ∃ pivot, (ok = true → Pivot.Median v.order (v.read m) lo (midpoint lo hi) (hi-1) pivot) ∧
    result v lo hi (v.read m pivot) m ok out t

private def chosen (v : View α) (lo last pivot : Nat) (s : Bank) :=
  (((entry v lo last s).set 5 (reg (v.pos pivot))).set 15 (reg (v.pos lo))).set 12 none

variable {v : View α} (g : Kernel p q) (a : Access p pol g.h v)

include a in
private theorem place (ready : v.ready m) (limit : last < v.n)
    (range : Within lo (last+1) pivot) (b : Bank) :
    PC g pol 7 m (chosen v lo last pivot b) (result v lo (last+1) (v.read m pivot) m) := by
  have low := range.1
  have high := range.2
  refine At.compute (g.partition.site 7) 6 (v.prior last) rfl ?_
  refine a.exchange (g.partition.site 8) ready (i := pivot) (by omega) limit rfl ?_ ?_
  · intro t live same
    refine before ?_ (one same range ⟨by omega,by omega⟩)
    refine At.write (g.partition.site 9) 10 (v.pos lo).toUInt64 rfl ?_
    refine At.write (g.partition.site 10) 11 (v.pos lo).toUInt64 rfl ?_
    have front : Front v.order (v.read m pivot) lo lo lo lo last (v.read t) := by
      have pos : v.read t last = v.read m pivot := by rw [same,swap_right]
      rw [←pos]
      exact Front.empty (by omega)
    exact At.rebase (start g a limit live front) rfl
  · exact fun deny => refused g ready deny rfl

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
    refine Produces.start g.partition (n := 17) (s := entry v lo last Bank.empty) ?_ rfl
    refine At.write (g.partition.site 0) 15 (v.pos lo).toUInt64 rfl ?_
    refine At.write (g.partition.site 1) 16 (v.pos (last+1)).toUInt64 rfl ?_
    refine At.compute (g.partition.site 2) 6 (v.prior last) rfl ?_
    refine At.compute (g.partition.site 3) 8 (v.span (Nat.le_of_lt inside)) rfl ?_
    refine At.compute (g.partition.site 4) 9 (half (j := last+1-lo) (by omega)) rfl ?_
    refine At.compute (g.partition.site 5) 7 (v.advance lo ((last+1-lo)/2)) rfl ?_
    obtain ⟨fuel,_,_,_,call_,idx,rfl,rfl,rfl,median⟩ := Pivot.run (x := lo) (y := mid) g a ready valid (by omega) (by omega)
    refine At.call g.h.pivot (g.partition.site 6) (fun b => b.set 5 (idx.bind fun j => reg (v.pos j)))
      call_ rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
    cases idx with
    | none =>
      exact At.finish (g.partition.site 40) (args v lo (last+1) none) rfl ⟨lo,by simp,none,rfl,rfl,ready,.same,median⟩
    | some which =>
      have mem := median.member
      have range : Within lo (last+1) which := ⟨by omega,by omega⟩
      apply At.weaken (At.rebase (place g a ready valid range) rfl)
      exact fun _ _ _ post => ⟨which,fun _ => median,post⟩

end Partition

end ViveProofs.Libraries.IndexedSort
