-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Trim

namespace Vive.Core.Reference.OctetLifetime
variable {m n : Memory} {s t : Store} {data : ByteArray} {v : ByteView} {i : Nat}

private inductive Removed (s : Store) (i : Nat) : Store → Prop
  | tail (end_ : i+1 = s.fst.size) (ran : forIn [:s.snd.size] s.shorten Store.tick = .ok out) : Removed s i out
  | interior (other : i+1 ≠ s.fst.size) : Removed s i (s.mark i)

private theorem Removed.exact (removed : Removed s i t) (packed : s.Packed) (inside : i < s.fst.size) :
    t.Packed ∧ ∀ j, t.read j = if j = i then none else s.read j := by
  cases removed with
  | interior other => exact ⟨packed.mark (by omega),Store.mark_read s i⟩
  | tail end_ loop =>
    rw [Std.Range.forIn_eq_forIn_range'] at loop
    obtain ⟨final_,kept⟩ := Store.trimmed packed.shorten (by simp [Store.shorten,Std.Range.size]) loop
    refine ⟨final_,fun j => ?_⟩
    rw [kept,Store.shorten_read,show s.last = i by unfold Store.last; omega]

/-- Shared returns restore the exact source value. Exclusive returns
    republish the initialized bytes under the source buffer's capacity. -/
inductive Restoration (data : ByteArray) : Bool → Value → Value → Prop
  | shared (v : Value) : Restoration data false v v
  | exclusive (cap : Nat) (xs : Array Value) :
      Restoration data true (.buffer cap xs) (.buffer cap (data.data.map Value.octet))

private theorem returned (stored : v.region = .stored r) (loan : readByteView slots i = .ok v) (root : liveAt slots src = .ok value)
    (raw : returnOctets slots m i src edit = .ok (updated,n)) :
    Restoration m.regions[v.region]! edit value updated ∧
      n = {m with regions := n.regions,vacantRegions := n.vacantRegions} ∧ Removed (store m) r (store n) := by
  obtain ⟨target,read,rest⟩ := Result.bind_ok raw
  cases Except.ok.inj (read.symm.trans loan)
  obtain ⟨before,held,rest⟩ := Result.bind_ok rest
  cases Except.ok.inj (held.symm.trans root)
  simp only [show v.region.stored? = some r by rw [stored]; rfl] at rest
  cases edit <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at rest
  case' true =>
    cases value <;> try contradiction
    simp only [pure_bind] at rest
  all_goals
    split at rest
    · rename_i tail
      obtain ⟨⟨_,_⟩,loop,done⟩ := Result.bind_ok rest
      cases done
      refine ⟨by constructor,rfl,.tail (beq_iff_eq.mp tail) ?_⟩
      exact loop
    · rename_i interior
      cases rest
      exact ⟨by constructor,rfl,.interior (fun eq => interior (beq_iff_eq.mpr eq))⟩

structure Reclaimed (m n : Memory) (r : ByteRegion) : Prop where
  stored : ∃ i, r = .stored i
  frame : n = {m with regions := n.regions,vacantRegions := n.vacantRegions}
  packed : (store n).Packed
  contents : ∀ i, (store n).read i = if .stored i = r then none else (store m).read i

/-- Retirement removes exactly the named region, including empty
    buffers. Every remaining occupied index retains its original bytes. -/
theorem returned_exact (init : (store m).Packed) (read : (store m).held v.region = some data)
    (loan : readByteView slots i = .ok v) (root : liveAt slots src = .ok value)
    (raw : returnOctets slots m i src edit = .ok (updated,n)) :
    Restoration data edit value updated ∧ Reclaimed m n v.region := by
  obtain ⟨r,stored,found⟩ := Store.held_at read
  obtain ⟨after,frame,removal⟩ := returned stored loan root raw
  rw [show m.regions[v.region]! = data from Store.held_payload read] at after
  obtain ⟨packed,exact_⟩ := removal.exact init (Store.inside found)
  exact ⟨after,⟨r,stored⟩,frame,packed,by simpa [stored] using exact_⟩

theorem Reclaimed.expired (h : Reclaimed m n v.region) : ¬Interleaving.valid n v := by
  rintro valid
  obtain ⟨r,stored⟩ := h.stored
  obtain ⟨_,live,_⟩ := (valid_iff stored).mp valid
  simp [h.contents,stored] at live

end Vive.Core.Reference.OctetLifetime
