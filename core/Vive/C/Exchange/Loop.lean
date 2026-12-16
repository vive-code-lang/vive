-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Single
import Vive.C.Exchange.Reverse

/-! Replaying one pair in the selected loop preserves the representation
of the updated array and the frame of the complete interval. -/
namespace Vive.C.Exchange
open Scalar (Place)
open Compaction.Rearrange (Exchange)
variable {e : Exchange} {base : Place} {ty : String} {xs ys : Array α}

def oneTurn (s : WordStore) (base : Place) (ty : String) (e : Exchange) (first width k : Nat) (h : Heap β) :=
  perform (locals s first width k) h (e.leaves.map (assignment (.cell ty base low) (.cell ty base high)))

theorem Backed.turn (m : Backed (.indexed base) e.paths project h (dense xs)) (once : e.paths.Nodup)
    (fit : i+n < UInt64.size) (active : k < n/2) (swapped : swapAt i n k xs = some ys) :
    Reaches (.indexed base) e.paths project (span i n) (oneTurn s base ty e i n k h) h (dense ys) := by
  obtain ⟨a,b⟩ := endpoints s (i := i) active
  have reaches {idx : Nat} (v : Scalar.Expr) (r : Reads (locals s i n k) v idx.toUInt64) (hi : idx < UInt64.size) :
      Points (.indexed base) (locals s i n k) (.cell ty base v) idx := by
    simpa [Ports.indexed,UInt64.toNat_ofNat_of_lt' hi] using Ports.atIndex (p := base) (other := base) (ty := ty) r
  have limits := indices (first := i) (Nat.le_refl (i+n)) active
  exact m.swap once (reaches low a (by omega)) (reaches high b (by omega)) swapped
    ⟨_,rfl,by omega,by omega⟩ ⟨_,rfl,by omega,by omega⟩

theorem Backed.turns (m : Backed (.indexed base) e.paths project h (dense xs)) (once : e.paths.Nodup)
    (fit : i+n < UInt64.size) (count : k+r ≤ n/2) (performed : iter (swapAt i n) xs k r = some ys) :
    Reaches (.indexed base) e.paths project (span i n) (iter (oneTurn s base ty e i n) h k r) h (dense ys) := by
  induction r generalizing h k xs with
  | zero =>
    cases Option.some.inj performed
    exact ⟨h,rfl,m,fun _ _ => rfl⟩
  | succ r ih =>
    cases step : swapAt i n k xs
    · simp [iter,step] at performed
    rename_i v
    have rest : iter (swapAt i n) v (k+1) r = some ys := by simpa [iter,step] using performed
    obtain ⟨t,write,live,frame₁⟩ := m.turn (s := s) (ty := ty) once fit (by omega) step
    obtain ⟨f,walk,out,frame₂⟩ := ih live (by omega) rest
    exact ⟨f,by rw [iter,write]; exact walk,out,frame₁.trans frame₂⟩

theorem Match.reverse (cert : Match ts ⟨base,ty,.reverse l width⟩ b yes no)
    (size : Reads s (len base) n) (same : n.toNat = xs.size) (left : Reads s l i) (count : Reads s width r)
    (init : Backed (.indexed base) cert.words.paths project h (dense xs)) :
    Agrees (.indexed base) cert.words.paths project (span i.toNat r.toNat) yes no (b.run s live h) h
      ((Core.IndexedBuffer.reverseRange xs i.toNat r.toNat).map (fun ys => dense ys)) := by
  obtain ⟨e,_,ok,snap,rfl⟩ := cert
  let op := (Plan.mk base ty (.reverse l width)).block e.leaves yes no snap
  have cond : op.guard_.eval s live = some (decide (i.toNat+r.toNat ≤ xs.size)) := by
    change test s (rangeTest _ _ _) = _
    rw [range size left count,same]
  have action : op.body.run s h = iter (oneTurn s base ty e i.toNat r.toNat) h 0 (r.toNat/2) := by
    simp only [op,Plan.block,Plan.body,Plan.places,Body.run,left,count]
    rfl
  by_cases inside : i.toNat+r.toNat ≤ xs.size
  · have worked : ∃ ys, Core.IndexedBuffer.reverseRange xs i.toNat r.toNat = some ys := by
      simp [Core.IndexedBuffer.reverseRange,inside]
    obtain ⟨ys,done_⟩ := worked
    simp only [done_,Option.map]
    apply Block.success (b := op) (by simp [cond,inside])
    rw [action]
    have bound : n.toNat < UInt64.size := n.toNat_lt
    exact init.turns ok.once (by omega) (by omega) ((turns xs inside).trans done_)
  · simp only [Core.IndexedBuffer.reverseRange,if_neg inside,Option.map]
    exact Block.refused (b := op) (by simp [cond,inside])

end Vive.C.Exchange
