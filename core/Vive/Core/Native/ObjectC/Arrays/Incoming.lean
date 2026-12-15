-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Arrays.Effects

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
open Machine (Scope Cells Match Packed)
open Locals (Frozen free)
open C.Objects.Arrays (Elements Action)
variable {t : ObjectShape} {ctx : Scope} {s : Slots} {c : Cells} {cells : Subarray Value} {e : Elements}

private theorem itemFrom {v : C.Objects.View} {j : UInt64}
    (st : Match ctx base m s c) (pins_ : Frozen passed need ctx c outer pins)
    (kind : e.count = none) (width : e.width = t.layout.size)
    (write : free pins (some dst)) (dst_ : ctx.kind dst = .element t none)
    (pos : (C.Objects.Machine.env ctx.vars c base).word x = some j)
    (read : c[e.source.slot]? = some (some (.descriptor v)))
    (live : Machine.Live ctx.alignments base m v t.layout.size true)
    (len : v.length.toNat = cells.size)
    (fields : ∀ i, i < cells.size → ∃ a, cells[i]? = some a ∧
       Packed m.regions[v.region]! t (ObjectCodec.address t (logical v) i) a)
    (checked : edge = some n ∨ (occurrence s m dst cells[j.toNat]?).ok) :
    Follows passed need ctx base m c outer pins (.borrowCell dst e.source.slot idx) (.item dst e x y edge)
      (occurrence s m dst cells[j.toNat]?) y n := by
  unfold Follows
  rw [C.Objects.Arrays.item_incoming kind read pos]
  by_cases hit : j < v.length
  · obtain ⟨a,at_,image⟩ := fields _ (len ▸ UInt64.lt_iff_toNat_lt.mp hit)
    let d : C.Objects.View := ⟨v.region,v.position j t.layout.size,1⟩
    have form : Machine.Holds ctx.alignments base m (ctx.kind dst) (.reference a) (.descriptor d) := by
      rw [dst_]
      exact .element live.protectedRegion live.resident.region rfl
        (by simpa [d,live.resident.position hit] using live.resident.room hit)
        (by simpa [d,live.resident.position hit] using image) (by simp)
    rw [at_]
    refine ⟨_,rfl,?_,st.updated (Machine.Scope.named dst_) form,noLoan pins_ write trivial⟩
    simp [occurrence,hit,width,d,C.Objects.Locals.write,st.size,Machine.Scope.named dst_]
  · have missed : ¬ j.toNat < cells.size := by rwa [←len,←UInt64.lt_iff_toNat_lt]
    rw [getElem?_neg cells j.toNat missed] at checked ⊢
    rw [checked.resolve_right (by simp [occurrence])]
    exact ⟨c,rfl,by simp [occurrence,hit],st,pins_,Locals.silent rfl,.same⟩

theorem incomingItem (st : Match ctx base m s c) (pins_ : Frozen passed need ctx c outer pins)
    (src : ctx.kind e.source.slot = .external e.source.slot t ∨ ctx.kind e.source.slot = .section t)
    (kind : e.count = none) (width : e.width = t.layout.size)
    (write : free pins (some dst)) (dst_ : ctx.kind dst = .element t none) (arg : ctx.words.arg idx = some x)
    (ran : runOp policy s m (.borrowCell dst e.source.slot idx) = .ok out) (checked : edge = some n ∨ out.ok) :
    Follows passed need ctx base m c outer pins (.borrowCell dst e.source.slot idx) (.item dst e x y edge) out y n := by
  obtain ⟨j,got,tail⟩ := Result.bind_ok ran
  obtain ⟨_,live,_⟩ := Result.bind_ok tail
  have pos := Machine.Eval.word (base := base) (st.arg got arg)
  rcases src with src | src <;> obtain ⟨_,read,rep⟩ := st.live (Machine.Scope.named src) live <;> rw [src] at rep
  · cases rep with
    | @external _ _ _ xs v _ _ len fields =>
      rw [select (.slice xs) live got] at ran
      cases ran
      exact itemFrom st pins_ kind width write dst_ pos read v len fields checked
  · cases rep with
    | @«section» _ _ xs v len fields =>
      rw [select (.slice xs) live got] at ran
      cases ran
      exact itemFrom st pins_ kind width write dst_ pos read v len fields checked
    | @sectionEmpty _ xs nil =>
      rw [select (.slice xs) live got,getElem?_neg xs j.toNat (by simp [nil])] at ran
      cases ran
      rw [checked.resolve_right (by simp [occurrence])]
      exact ⟨c,rfl,by simp [Action.eval,Elements.fetch,kind,read,pos,C.Objects.Arrays.null,occurrence],st,pins_,Locals.silent rfl,.same⟩

end Vive.Core.Native.ObjectC.Arrays
