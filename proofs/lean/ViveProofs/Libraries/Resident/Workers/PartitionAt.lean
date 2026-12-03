-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Kernel
import ViveProofs.Libraries.IndexedSort.Model.Partition

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace PartitionAt

def args (v : Window) (data : Storage) (pos lo hi : Nat) (bounds : Option (Nat × Nat)) : Slots :=
  v.childArgs data ++ #[reg lo,reg hi,reg pos,bounds.bind fun lr => reg lr.1,bounds.bind fun lr => reg lr.2]

def result (v : Window) (pos lo hi : Nat) (key : Value) (data : Storage) (m : Memory) : Post := fun ok out after =>
  ∃ t b, ok = b.isSome ∧ out = args v t pos lo hi b ∧ after = m ∧ v.Valid t ∧ Edits lo hi (v.read data) (v.read t) ∧
    match b with
    | none => v.mayRefuse
    | some (l,r) => Split v.order key lo l r hi (v.read t)

private abbrev PC (g : Engine p) (pol : RunPolicy) := At p pol g.partitionAt.proc 18

private def entry (v : Window) (data : Storage) (pos lo last : Nat) (s : Bank) :=
  (((((v.child data s).set 4 (reg lo)).set 5 (reg (last+1))).set 6 (reg pos)).set 7 none).set 8 none

private def scan (v : Window) (data : Storage) (pos lo l k last : Nat) (s : Bank) :=
  ((((entry v data pos lo last s).set 9 (reg last)).set 10 (reg l)).set 11 (reg k)).set 12 none

private def group (v : Window) (data : Storage) (pos lo l r k last : Nat) (s : Bank) :=
  (scan v data pos lo l k last s).set 14 (reg r)

variable {v : Window} {g : Engine p}

private theorem refused (g : Engine p) (ready : v.Valid data) (deny : v.mayRefuse)
    (held : Prefix (args v data pos lo hi none) (packed 18 s)) : PC g pol 36 m s (result v pos lo hi key data m) :=
  At.finish (g.partitionAt_.site 36) (args v data pos lo hi none) held ⟨data,none,rfl,rfl,rfl,ready,.same,deny⟩

private theorem before (h : PC g pol pc m s (result v pos lo hi key t m)) (e : Edits lo hi (v.read data) (v.read t)) :
    PC g pol pc m s (result v pos lo hi key data m) := by
  apply h.weaken
  rintro tag out after ⟨res,b,eq,fields,mem,live,steps,split⟩
  exact ⟨res,b,eq,fields,mem,live,e.trans steps,split⟩

theorem one (h : v.read t = swap (v.read data) i j) (a : Within lo hi i) (b : Within lo hi j) :
    Edits lo hi (v.read data) (v.read t) := h ▸ Edits.one a b

variable (g : Engine p) (a : g.Accepts v) (limit : last < v.n)

include limit in
private theorem finish (ready : v.Valid data) (front : Front v.order key lo l r last last (v.read data)) (b : Bank) :
    PC g pol 32 m (group v data pos lo l r last last b) (result v pos lo (last+1) key data m) := by
  have start := front.start
  have gap := front.gap
  have seen := front.seen
  refine g.exchange (g.partitionAt_.site 32) ready (i := r) (by omega) limit rfl (fun _ => rfl) ?_
  intro t live same
  refine At.write (g.partitionAt_.site 33) 7 l.toUInt64 rfl ?_
  refine At.compute (g.partitionAt_.site 34) 8 (inc r) rfl ?_
  exact At.finish (g.partitionAt_.site 35) (args v t pos lo (last+1) (some (l,r+1))) rfl
    ⟨t,some (l,r+1),rfl,rfl,rfl,live,one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩,same ▸ front.finish⟩

end PartitionAt

namespace PartitionAt

private def Next (g : Engine p) (pol : RunPolicy) (v : Window) (key : Value) (m : Memory) (pos lo k last : Nat) :=
  ∀ l r data, v.Valid data → Front v.order key lo l r (k+1) last (v.read data) → ∀ b,
    PC g pol 20 m (group v data pos lo l r (k+1) last b) (result v pos lo (last+1) key data m)

private def tested (v : Window) (data : Storage) (pos lo l r k last : Nat) (rank : UInt64) (b : Bank) :=
  (group v data pos lo l r k last b).put 12 rank

variable {v : Window} {key : Value} {lo l r k last : Nat} (g : Engine p) (a : g.Accepts v)
  (limit : last < v.n)

private theorem advance (more : Next g pol v key m pos lo k last) (ready : v.Valid data)
    (placed : Front v.order key lo l r (k+1) last (v.read data)) (rank : UInt64) (b : Bank) :
    PC g pol 28 m (tested v data pos lo l r k last rank b) (result v pos lo (last+1) key data m) := by
  refine At.drop (g.partitionAt_.site 28) rank rfl rfl ?_
  refine At.compute (g.partitionAt_.site 29) 11 (inc k) rfl (At.jump (g.partitionAt_.site 30) ?_)
  exact At.rebase (more l r data ready placed) rfl

include limit in
private theorem insert (more : Next g pol v key m pos lo k last) (ready : v.Valid data)
    (front : Front v.order key lo l r k last (v.read data)) (inside : k < last)
    (rank : UInt64) (cmp : Three v.order (v.read data k) key rank) (smaller : rank ≠ 2) (b : Bank) :
    PC g pol 23 m (tested v data pos lo l r k last rank b) (result v pos lo (last+1) key data m) := by
  have row := front.start
  have mid := front.gap
  have scan := front.seen
  have ihL : Within lo (last+1) l := ⟨by omega,by omega⟩
  have ihR : Within lo (last+1) r := ⟨by omega,by omega⟩
  have ihK : Within lo (last+1) k := ⟨by omega,by omega⟩
  refine g.exchange (g.partitionAt_.site 23) ready (i := r) (j := k) (by omega) (by omega) rfl (fun _ => rfl) ?_
  intro u valid first
  refine before ?_ (one first ihR ihK)
  refine At.eq (g.partitionAt_.site 24) rank rfl ?_ ?_
  · intro same
    obtain ⟨le,ge⟩ := cmp.equal same
    have placed : Front v.order key lo l (r+1) (k+1) last (v.read u) := first ▸ front.middle inside le ge
    refine At.compute (g.partitionAt_.site 27) 14 (inc r) rfl ?_
    exact At.rebase (advance g more valid placed rank) rfl
  · intro _
    refine g.exchange (g.partitionAt_.site 25) valid (i := l) (j := r) (by omega) (by omega) rfl (fun _ => rfl) ?_
    intro t live second
    have placed : Front v.order key lo (l+1) (r+1) (k+1) last (v.read t) := by
      rw [second,first]
      exact front.low inside (cmp.left smaller)
    refine before ?_ (one second ihL ihR)
    refine At.compute (g.partitionAt_.site 26) 10 (inc l) rfl ?_
    refine At.compute (g.partitionAt_.site 27) 14 (inc r) rfl ?_
    exact At.rebase (advance g more live placed rank) rfl

include a limit in
/-- The middle and upper regions grow until the scan reaches the pivot. -/
private theorem middle {k l r : Nat} {data : Storage} (ready : v.Valid data)
    (front : Front v.order key lo l r k last (v.read data)) (b : Bank) :
    PC g pol 20 m (group v data pos lo l r k last b) (result v pos lo (last+1) key data m) := by
  have hi := front.limit
  refine At.lt (g.partitionAt_.site 20) (Nat.lt_of_le_of_lt hi (Nat.lt_trans limit v.sized)) (Nat.lt_trans limit v.sized) rfl rfl ?_ ?_
  · intro inside
    have more : Next g pol v key m pos lo k last := fun _ _ _ => middle
    refine a.compare (g.partitionAt_.site 21) ready (i := k) (by omega) limit rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      change Three _ _ _ _ at cmp
      rw [front.atLast] at cmp
      refine At.eq (g.partitionAt_.site 22) rank rfl ?_ ?_
      · intro greater
        exact advance g more ready (front.high inside (cmp.upper greater)) rank b
      · intro smaller
        exact insert g limit more ready front inside rank cmp smaller b
    · exact fun deny => refused g ready deny rfl
  · intro ended
    have eq : k = last := by omega
    subst k
    exact finish g limit ready front b
termination_by last-k
decreasing_by omega

end PartitionAt

namespace PartitionAt

private def Following (g : Engine p) (pol : RunPolicy) (v : Window) (key : Value) (m : Memory) (pos lo k last : Nat) :=
  ∀ l data, v.Valid data → Front v.order key lo l l (k+1) last (v.read data) → ∀ b,
    PC g pol 7 m (scan v data pos lo l (k+1) last b) (result v pos lo (last+1) key data m)

variable {v : Window} {key : Value} {lo l k last : Nat} (g : Engine p) (a : g.Accepts v)
  (limit : last < v.n)

include limit in
private theorem divide (more : Following g pol v key m pos lo k last) (ready : v.Valid data)
    (front : Front v.order key lo l l k last (v.read data)) (inside : k < last)
    (rank : UInt64) (cmp : Three v.order (v.read data k) key rank) (b : Bank) :
    PC g pol 10 m ((scan v data pos lo l k last b).put 12 rank) (result v pos lo (last+1) key data m) := by
  have row := front.start
  have seen := front.seen
  refine g.exchange (g.partitionAt_.site 10) ready (i := l) (j := k) (by omega) (by omega) rfl (fun _ => rfl) ?_
  intro t live same
  refine before ?_ (one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  refine At.selectEq (g.partitionAt_.site 11) rank 1 0 rfl rfl rfl (fun _ => rfl) ?_ ?_
  · intro lt
    refine At.drop (g.partitionAt_.site 12) rank rfl rfl ?_
    refine At.compute (g.partitionAt_.site 13) 10 (inc l) rfl ?_
    refine At.compute (g.partitionAt_.site 14) 11 (inc k) rfl (At.jump (g.partitionAt_.site 15) ?_)
    exact At.rebase (more (l+1) t live (same ▸ front.lowSwap inside (cmp.lower lt))) rfl
  · intro high
    refine At.drop (g.partitionAt_.site 12) rank rfl rfl ?_
    refine At.compute (g.partitionAt_.site 13) 10 (UInt64.add_zero l.toUInt64) rfl ?_
    refine At.compute (g.partitionAt_.site 14) 11 (inc k) rfl (At.jump (g.partitionAt_.site 15) ?_)
    exact At.rebase (more l t live (same ▸ front.highSwap inside (cmp.right high))) rfl

include a limit in
private theorem enterMiddle (ready : v.Valid data) (front : Front v.order key lo l l k last (v.read data))
    (inside : k < last) (eq : v.order.le (v.read data k) key ∧ v.order.le key (v.read data k)) (b : Bank) :
    PC g pol 17 m (scan v data pos lo l k last b) (result v pos lo (last+1) key data m) := by
  have row := front.start
  have seen := front.seen
  refine g.exchange (g.partitionAt_.site 17) ready (i := l) (j := k) (by omega) (by omega) rfl (fun _ => rfl) ?_
  intro t live same
  refine before ?_ (one same ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  refine At.compute (g.partitionAt_.site 18) 14 (inc l) rfl ?_
  refine At.compute (g.partitionAt_.site 19) 11 (inc k) rfl ?_
  exact At.rebase (middle g a limit live (same ▸ front.middle inside eq.1 eq.2)) rfl

include a limit in
/-- The initial pass needs only two frontiers until it first encounters
    an element equal to the pivot. -/
private theorem start {k l : Nat} {data : Storage} (ready : v.Valid data)
    (front : Front v.order key lo l l k last (v.read data)) (b : Bank) :
    PC g pol 7 m (scan v data pos lo l k last b) (result v pos lo (last+1) key data m) := by
  have hi := front.limit
  refine At.lt (g.partitionAt_.site 7) (Nat.lt_of_le_of_lt hi (Nat.lt_trans limit v.sized)) (Nat.lt_trans limit v.sized) rfl rfl ?_ ?_
  · intro inside
    refine a.compare (g.partitionAt_.site 8) ready (i := k) (by omega) limit rfl (fun _ => rfl) ?_ ?_
    · intro rank cmp
      change Three _ _ _ _ at cmp
      rw [front.atLast] at cmp
      refine At.eq (g.partitionAt_.site 9) rank rfl ?_ ?_
      · intro eq
        refine At.drop (g.partitionAt_.site 16) rank rfl rfl ?_
        exact At.rebase (enterMiddle g a limit ready front inside (cmp.equal eq)) rfl
      · intro _
        exact divide g limit (fun _ _ => start) ready front inside rank cmp b
    · exact fun deny => refused g ready deny rfl
  · intro finished
    have eq : k = last := by omega
    subst k
    refine At.write (g.partitionAt_.site 31) 14 l.toUInt64 rfl ?_
    exact finish g limit ready front b
termination_by last-k
decreasing_by omega

include a in
theorem run (ready : v.Valid data) (hi_ : hi ≤ v.n) (inside : Within lo hi pos) :
    Produces p pol (Machine.frame g.partitionAt.proc (args v data pos lo hi none)) m
      (result v pos lo hi (v.read data pos) data m) := by
  have low := inside.1
  have high := inside.2
  cases hi with
  | zero => omega
  | succ last =>
    have bound : last < v.n := by omega
    let body := g.partitionAt_
    refine beginWorker body (n := 18) (s := entry v data pos lo last Bank.empty) ?_ (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
    refine At.write (body.site 0) 15 lo.toUInt64 rfl ?_
    refine At.write (body.site 1) 16 (last+1).toUInt64 rfl ?_
    refine At.write (body.site 2) 17 pos.toUInt64 rfl ?_
    refine At.compute (body.site 3) 9 (dec last) rfl ?_
    refine g.exchange (body.site 4) ready (i := pos) (by omega) bound rfl (fun _ => rfl) ?_
    intro t live same
    refine before ?_ (one same inside ⟨by omega,by omega⟩)
    refine At.write (body.site 5) 10 lo.toUInt64 rfl ?_
    refine At.write (body.site 6) 11 lo.toUInt64 rfl ?_
    have front : Front v.order (v.read data pos) lo lo lo lo last (v.read t) := by
      have eq : v.read t last = v.read data pos := by rw [same,swap_right]
      rw [←eq]
      exact Front.empty (by omega)
    exact At.rebase (start g a bound live front) rfl

end PartitionAt

end ViveProofs.Libraries.Resident
