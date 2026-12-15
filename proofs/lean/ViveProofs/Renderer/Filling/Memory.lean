-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Filling
import ViveProofs.Renderer.Filling.Prefix
import Vive.Core.IndexedBuffer.Operations
import ViveProofs.Renderer.Filling.Stores

namespace Vive.Core.IndexedBuffer
theorem splice_fill (xs : Array α) (seed : α) (start : lo ≤ xs.size) (ordered : lo ≤ hi) :
    let ys := splice xs lo hi (Array.replicate (hi-lo) seed)
    ys.size = max xs.size hi ∧
      ∀ i, ys[i]? = if lo ≤ i ∧ i < hi then some seed else xs[i]? := by
  simp only [splice,Array.take,Array.drop]
  constructor
  · simp; omega
  · intro i
    simp [Array.getElem?_append,Array.getElem?_replicate,Array.getElem?_extract,Nat.min_eq_left start]
    repeat' first | split | omega | rfl
    · congr 2;omega
    · rw [Array.getElem?_eq_none (by omega)]
end Vive.Core.IndexedBuffer

namespace Vive.C.Filling
open Scalar (Place)
open Exchange (Address Heap WordStore test len Reads)
open Compaction.Rearrange (Path)

def Block.ports (b : Block) := Exchange.Ports.mk b.dst [] b.seed

structure Inputs where
  size : UInt64
  cap : UInt64
  first : Option UInt64
  stop : UInt64

def Inputs.start (x : Inputs) := (x.first.map UInt64.toNat).getD (min x.size.toNat x.stop.toNat)
def Inputs.fits (x : Inputs) := x.start ≤ x.size.toNat ∧ x.start ≤ x.stop.toNat ∧ x.stop.toNat ≤ x.cap.toNat
instance (x : Inputs) : Decidable x.fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

structure Matches (x : Inputs) (b : Block) (s : WordStore) : Prop where
  size : Reads s (len b.dst) x.size
  cap : Reads s b.capacity x.cap
  first : b.first.mapM (Exchange.word s) = some x.first
  stop : Reads s b.stop x.stop

theorem Matches.guard_ (h : Matches x b s) :
    test s b.guard_ = some (decide x.fits) := by
  have room := Exchange.through h.stop h.cap
  have arg := h.first
  unfold Block.guard_
  cases tag : b.first <;> rw [tag] at arg
  · have absent : x.first = none := Option.some.inj arg.symm
    simpa [Inputs.fits,Inputs.start,absent,Nat.min_le_left,Nat.min_le_right] using room
  · rename_i a
    obtain ⟨i,read,same⟩ := Option.bind_eq_some.mp arg
    have found : x.first = some i := Option.some.inj same.symm
    have yes := Exchange.both (Exchange.both (Exchange.through read h.stop) (Exchange.through read h.size)) room
    simpa [Inputs.fits,Inputs.start,found,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm] using yes

theorem Matches.lower (h : Matches x b s) :
    Reads s (b.first.getD (len b.dst)) (x.first.getD x.size) := by
  have ref := h.first
  cases tag : b.first <;> rw [tag] at ref
  · have absent : x.first = none := Option.some.inj ref.symm
    simpa [absent] using h.size
  · obtain ⟨i,read,same⟩ := Option.bind_eq_some.mp ref
    have found : x.first = some i := Option.some.inj same.symm
    simpa [found] using read

private def indices (power first stop phase : Nat) :=
  (stores power (stop-first) phase).map (first+·)

private theorem inside : i ∈ indices power first stop phase ↔ first ≤ i ∧ i < stop := by
  simp only [indices,List.mem_map,stores_cover]
  constructor
  · rintro ⟨_,_,_⟩; omega
  · intro _; exact ⟨i-first,by omega,by omega⟩

def grow (s : WordStore) (b : Block) (old hi : UInt64) : WordStore :=
  if old < hi then fun p => if p = .field b.dst "len" then some hi else s p else s

private theorem in_range : i ∈ List.range' lo (hi-lo) ↔ lo ≤ i ∧ i < hi := by
  rw [List.mem_range'_1]; omega

/-- A positional literal reads the listed source leaves into the
    corresponding declared destination leaves. -/
def snapshot (h : Heap β) (b : Block) (ps : List Path) (p : Path) : Option β :=
  if b.fields = [] then h (b.ports.leaf none p) else
    ((ps.zip (b.fields.map fun name => [name])).lookup p).bind (fun q => h (b.ports.leaf none q))

private theorem lookup_self (ps : List Path) (mem : p ∈ ps) : (ps.zip ps).lookup p = some p := by
  induction ps with
  | nil => cases mem
  | cons q ps ih =>
    by_cases eq : p = q
    · subst q; simp
    · have tail : p ∈ ps := by simpa [eq] using mem
      have diff : (p == q) = false := by simp [eq]
      simp [List.lookup,diff,ih tail]

theorem read_seed (h : Heap β) (order : Block.captures b ps) (member : p ∈ ps) :
    snapshot h b ps p = h (b.ports.leaf none p) := by
  unfold snapshot
  split
  · rfl
  · have same := order.resolve_left (by assumption)
    rw [←same,lookup_self ps member]
    rfl

def changeCells (h : Heap β) (b : Block) (paths : List Path) (lo hi phase : Nat) : Heap β :=
  let value := snapshot h b paths
  match b.order with
  | .linear => (List.range' lo (hi-lo)).foldl (put b.dst paths value) h
  | .aligned p cap => reusePrefix b.dst paths value h lo (hi-lo) none cap
      (fun k => indices p lo (lo+k) phase)
  | .prefix head cap => reusePrefix b.dst paths value h lo (hi-lo) (some head) cap
      (fun k => List.range' lo k)

private theorem ordered_cells (h : Heap β) (b : Block) (paths : List Path) (lo hi phase : Nat) :
    changeCells h b paths lo hi phase =
      (List.range' lo (hi-lo)).foldl (put b.dst paths (snapshot h b paths)) h := by
  unfold changeCells
  split
  · rfl
  · apply reusePrefix_ordered
    intro k i; rw [inside,List.mem_range'_1]
  · exact reusePrefix_ordered (fun _ _ => Iff.rfl)

/-- The guard runs before all writes. The update reads the seed only
    when there are stores and uses the same entry snapshot throughout. -/
def run (b : Block) (s : WordStore) (h : Heap β) (paths : List Path) (phase : Nat) :
    Option (String × WordStore × Heap β) := do
  if !(← test s b.guard_) then return (b.no,s,h)
  let lo ← Exchange.word s (b.first.getD (len b.dst))
  let hi ← Exchange.word s b.stop
  if lo < hi then
    let old ← Exchange.word s (len b.dst)
    return (b.yes,grow s b old hi,changeCells h b paths lo.toNat hi.toNat phase)
  return (b.yes,s,h)

private theorem Matches.run (m : Matches x b s) :
    run b s h paths phase = if x.fits then
      some (b.yes,grow s b x.size x.stop,changeCells h b paths x.start x.stop.toNat phase)
    else some (b.no,s,h) := by
  rw [Filling.run,m.guard_,m.lower,m.stop,m.size]
  by_cases fit : x.fits
  · simp [fit,UInt64.lt_iff_toNat_lt]
    split
    · have same : (x.first.getD x.size).toNat = x.start := by
        unfold Inputs.start
        cases t : x.first <;> simp_all; omega
      rw [same]
    · have range : x.stop.toNat ≤ x.size.toNat ∧ x.start = x.stop.toNat := by
        unfold Inputs.fits Inputs.start at fit
        unfold Inputs.start
        cases t : x.first <;> simp_all <;> omega
      simp [grow,UInt64.lt_iff_toNat_lt,Nat.not_lt.mpr range.1,ordered_cells,range.2]
  · simp [fit]

def Represents (b : Block) (paths : List Path) (h : Heap β) (xs : Array α)
    (project : α → Path → β) :=
  ∀ (i : Nat) v, xs[i]? = some v → ∀ p ∈ paths, h (b.ports.leaf i p) = some (project v p)

structure Result (b : Block) (x : Inputs) (paths : List Path) (project : α → Path → β)
    (ys : Array α) (s u : WordStore) (h v : Heap β) : Prop where
  length_ : (u (.field b.dst "len")).map UInt64.toNat = some ys.size
  words : ∀ p ≠ .field b.dst "len", u p = s p
  cells : Represents b paths v ys project
  elsewhere : ∀ loc, (∀ i, x.start ≤ i → i < x.stop.toNat → ∀ p ∈ paths,
    loc ≠ b.ports.leaf i p) → v loc = h loc

def Reply (b : Block) (x : Inputs) (paths : List Path) (project : α → Path → β)
    (s : WordStore) (h : Heap β) (phase : Nat) : Option (Array α) → Prop
  | none => run b s h paths phase = some (b.no,s,h)
  | some ys => ∃ u v, run b s h paths phase = some (b.yes,u,v) ∧
      Result b x paths project ys s u h v

theorem agrees (layout : Block.captures b paths) (m : Matches x b s) (length_ : xs.size = x.size.toNat)
    (live : Represents b paths h xs project)
    (snapshot : ∀ p ∈ paths, h (b.ports.leaf none p) = some (project seed p)) :
    Reply b x paths project s h phase
      (Core.IndexedBuffer.fillRange xs x.cap.toNat (x.first.map UInt64.toNat) x.stop.toNat seed) := by
  unfold Core.IndexedBuffer.fillRange
  rw [length_]
  change Reply _ _ _ _ _ _ _ (if x.fits then some (Core.IndexedBuffer.splice xs x.start x.stop.toNat
    (Array.replicate (x.stop.toNat-x.start) seed)) else none)
  split
  · rename_i fits
    obtain ⟨size,cell⟩ := Core.IndexedBuffer.splice_fill xs seed (length_ ▸ fits.1) fits.2.1
    refine ⟨grow s b x.size x.stop,changeCells h b paths x.start x.stop.toNat phase,
      by rw [m.run,if_pos fits],?_,?_,?_,?_⟩
    · have read : s (.field b.dst "len") = some x.size := m.size
      rw [size,length_]
      unfold grow
      split <;> simp_all [UInt64.lt_iff_toNat_lt] <;> omega
    · intro p diff; unfold grow; split <;> simp [diff]
    · intro i v hit p member
      rw [cell] at hit
      rw [ordered_cells]
      change (List.range' _ _).foldl _ h ⟨.cell b.dst i,p⟩ = _
      rw [assigned _ member]
      simp only [in_range]
      split at hit
      · rename_i yes; cases hit; rw [if_pos yes,read_seed h layout member]; exact snapshot p member
      · rename_i no; rw [if_neg no]; exact live i v hit p member
    · intro loc away
      rw [ordered_cells]
      exact unchanged _ (fun i hit p member =>
        away i (in_range.mp hit).1 (in_range.mp hit).2 p member)
  · rename_i refused
    exact m.run.trans (if_neg refused)

/-- The managed C worker has abstract typed addresses. Its ordered
    interpretation gives the same edge, descriptor and complete heap. -/
theorem run_ordered (b : Block) (s : WordStore) (h : Heap β) (paths : List Path) (phase : Nat) :
    run b s h paths phase = run {b with order := .linear} s h paths 0 := by
  unfold run
  simp only [ordered_cells h b paths _ _ phase]
  rfl

end Vive.C.Filling
