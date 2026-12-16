-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Dense

/-! Dense exchanges and swaps take their full Core effect, including
refusal and self-exchange, on the physical leaf heap. -/
namespace Vive.C.Exchange
open Compaction.Rearrange (Exchange)

theorem Backed.swap {i j : Nat} {e : Exchange} (m : Backed t e.paths project h (dense xs)) (once : e.paths.Nodup)
    (u : Points t s left i) (v : Points t s right j)
    (action : Core.IndexedBuffer.swap xs i j = some out) {keys : Key → Prop} (one : keys i) (two : keys j) :
    Reaches t e.paths project keys (perform s h (e.leaves.map (assignment left right))) h (dense out) := by
  unfold Core.IndexedBuffer.swap at action
  split at action <;> rename_i hi
  · split at action <;> rename_i hj
    · cases Option.some.inj action
      rw [swap_contents]
      exact m.transfers once u v (show dense xs none i = some xs[i] by simp [dense,offered,hi])
        (show dense xs none j = some xs[j] by simp [dense,offered,hj]) one two
    · cases action
  · cases action

theorem Match.swap (cert : Match ts ⟨base,ty,.swap l r a⟩ b yes no) {xs : Array α}
    (size : Reads s (len base) n) (same : n.toNat = xs.size)
    (left : Reads s l i) (right : Reads s r j) (known : Defined s a)
    (init : Backed (.indexed base) cert.words.paths project h (dense xs)) :
    Agrees (.indexed base) cert.words.paths project (touched i.toNat j.toNat) yes no (b.run s live h) h
      ((Core.IndexedBuffer.swap xs i.toNat j.toNat).map (fun ys => dense ys)) := by
  obtain ⟨e,_,ok,snap,rfl⟩ := cert
  let op := (Plan.mk base ty (.swap l r a)).block e.leaves yes no snap
  have cond : op.guard_.eval s live = some (decide (i.toNat < xs.size ∧ j.toNat < xs.size)) := by
    change test s _ = _
    rw [pair size left right known,same]
  by_cases fits : i.toNat < xs.size ∧ j.toNat < xs.size
  · have move : Core.IndexedBuffer.swap xs i.toNat j.toNat = some (xs.swap i.toNat j.toNat fits.1 fits.2) := by
      simp [Core.IndexedBuffer.swap,fits.1,fits.2]
    simp only [move,Option.map]
    apply Block.success (b := op) (by simp [cond,fits])
    exact init.swap ok.once (Ports.atIndex left) (Ports.atIndex right) move (.inl rfl) (.inr rfl)
  · have failed : Core.IndexedBuffer.swap xs i.toNat j.toNat = none := by
      by_cases a : i.toNat < xs.size
      · simp [Core.IndexedBuffer.swap,a,show ¬ j.toNat < xs.size by omega]
      · simp [Core.IndexedBuffer.swap,a]
    simp only [failed,Option.map]
    exact Block.refused (b := op) (by simp [cond,fits])

def extent (p : Scalar.Place) (fixed : Option Nat) := fixed.elim (len p) fun size => Scalar.Expr.literal .int size

theorem fixed (s : WordStore) (p : Scalar.Place) (bound : n < UInt64.size) :
    Reads s (extent p (some n)) n.toUInt64 := by
  change n < 2^64 at bound
  simp [extent,Reads,word]
  omega

theorem Match.exchange (cert : Match ts ⟨base,ty,.exchange index var fixed_⟩ b yes no) {xs : Array α}
    (size : Reads s (extent base fixed_) n) (same : n.toNat = xs.size)
    (read : Reads s index i) (init : Backed ⟨base,[],var⟩ cert.words.paths project h (dense xs (some val))) :
    Agrees ⟨base,[],var⟩ cert.words.paths project (touched i.toNat none) yes no (b.run s live h) h
      ((Core.IndexedBuffer.exchange xs i.toNat val).map fun (ys,v) => dense ys (some v)) := by
  obtain ⟨e,_,ok,snap,rfl⟩ := cert
  let op := (Plan.mk base ty (.exchange index var fixed_)).block e.leaves yes no snap
  let t := Ports.mk base [] var
  have cond : op.guard_.eval s live = some (decide (i.toNat < xs.size)) := by
    change test s (lt index (extent base fixed_)) = _
    rw [below read size,same]
  unfold Core.IndexedBuffer.exchange
  by_cases hi : i.toNat < xs.size
  · simp only [dif_pos hi,Option.map]
    apply Block.success (b := op) (by simp [cond,hi])
    change Reaches t _ _ _ _ _ (dense (xs.set i.toNat val) (some xs[i.toNat]))
    rw [offer_contents]
    exact init.transfers ok.once (Ports.atIndex read) (t.there s)
      (show dense xs (some val) i.toNat = some xs[i.toNat] by simp [dense,offered,hi]) rfl (.inl rfl) (.inr rfl)
  · simp only [dif_neg hi,Option.map]
    exact Block.refused (b := op) (by simp [cond,hi])

end Vive.C.Exchange
