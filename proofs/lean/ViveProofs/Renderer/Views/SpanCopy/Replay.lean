-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.SpanCopy.Rows
import ViveProofs.Renderer.Views.SpanCopy.Link
import Vive.C.Views.SpanCopy.Program

/-! After the skipped prefix, the scalar scratch slots may
    contain intermediate values. The one remaining fitted iteration
    overwrites all of them and reaches the exact same frame and heap. -/
namespace ViveProofs.Renderer.Views.SpanCopy
open Vive C.Views C.Views.SpanCopy
open Workers (WordVal)
open C.Views.Lanes (word)
open Paint (slot)
variable {w : Worker} {p : Plan} {a : Template w p} {s : Slots} {j : Job} {i : UInt64}

variable {bases : Bool → Location} {m : Heap}

private theorem passes (take : j.test p) : j.count > 1 := by simp [Job.test] at take; exact take.2

theorem progress (take : j.test p) : 0 < j.skip ∧ j.skip+1 = j.count.toNat := by
  have lt_ : 1 < j.count.toNat := UInt64.lt_iff_toNat_lt.mp (passes take)
  unfold Job.skip
  omega

theorem fits (take : j.test p) : Room j j.count.toNat := room (passes take)

theorem before (c : Shape w p) (h : At c.slots s j j.first) (cover : Covers j bases m)
    (span : Room j n) (le : k ≤ n) :
    ∃ t data, j.history m k = some data ∧ Covers j bases data ∧
      Tour w p s m (k*c.length) t data ∧ At c.slots t j (j.index k) ∧ Agrees c.slots c.edits s t := by
  induction k with
  | zero =>
    refine ⟨s,m,rfl,cover,?_,by simpa,fun _ _ _ => rfl⟩
    simpa using (show Tour w p s m 0 s m from .stop)
  | succ k ih =>
    obtain ⟨t,mid,ran,live,trace,at_,kept⟩ := ih (by omega)
    obtain ⟨b,out,visit_,alive⟩ := live.step span (show k < n by omega)
    have final := trace.then_ (once c at_ span (by omega) visit_)
    refine ⟨publish c.slots c.edits t j (j.index k) b,out,visit_.more ran,alive,?_,?_,kept.after at_ (edits c)⟩
    · rw [Nat.succ_mul,Nat.add_comm]; exact final
    · rw [next]; exact at_.published (edits c) b

theorem replay (c : Shape w p) (len : cost w p = c.length) (h : At c.slots s j j.first)
    (cover : Covers j bases m) (take : j.test p) :
    ∃ t out, p.resume j w s m = some ⟨p.fallback,t,out⟩ ∧ Tour w p s m (j.count.toNat*c.length) t out := by
  obtain ⟨positive,n⟩ := progress take
  have span := fits take
  have lt_ : j.skip < j.count.toNat := by omega
  obtain ⟨t,mid,ran,live,trace,at_,kept⟩ := before c h cover span (show j.skip ≤ j.count.toNat by omega)
  obtain ⟨b,out,visit_,_⟩ := live.step span lt_
  let i := j.index j.skip
  let resumed := slot s c.slots.cursor i
  let finish := publish c.slots c.edits t j i b
  have step_ : Tour w p resumed mid c.length finish out := by
    have a := h.advance i
    have same := Agrees.same (b:=b) a at_ (edits c) (kept.shifted i)
    have step_ := once c a span lt_ visit_
    rw [same] at step_
    exact step_
  refine ⟨finish,out,?_,?_⟩
  · have shifted : putWord w.vars s p.window.cursor (j.index j.skip) = some resumed :=
      Paint.storeSlot c.slots.positions.1 h.idx
    simp [Plan.resume,ran,shifted,len,step_.run]
  · rw [←n,Nat.succ_mul,Nat.add_comm]
    exact trace.then_ (once c at_ span lt_ visit_)

theorem invoked (code : C.Copying.Ordered.Checked clang header) (cover : Covers j bases m)
    (initial : Renderer.Copying.Allocations.Mirror addresses m flat) (take : j.test p) :
    ∃ heap out, j.history m j.skip = some heap ∧
      C.Copying.Ordered.invoke header clang helpers (arguments j addresses j.skip) flat = some out ∧
      Renderer.Copying.Allocations.Mirror addresses heap out := by
  obtain ⟨pos,n⟩ := progress take
  exact linked code (fits take) cover initial pos (by omega)

end ViveProofs.Renderer.Views.SpanCopy
