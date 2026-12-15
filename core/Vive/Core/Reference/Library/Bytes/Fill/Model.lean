-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Edit.Model
import Vive.Core.Reference.WindowCall

/-! The public window operation checks the byte and both range endpoints.
    An empty range keeps the parent address, even at the end of the view. -/
namespace Vive.Core.Reference.Library.Bytes.Fill
open Adapter

structure Request where
  view : ByteView
  mem : Memory
  policy : RunPolicy
  first : UInt64
  count : UInt64
  value : UInt64
  valid : Backed mem view
  external : view.external

inductive Route where | ready | wide | outside deriving DecidableEq
namespace Request
def fits (r : Request) := r.first.toNat + r.count.toNat ≤ r.view.length
instance (r : Request) : Decidable r.fits := inferInstanceAs (Decidable (_+_ ≤ _))
def route (r : Request) := if r.value ≤ 255 then if r.fits then Route.ready else .outside else .wide
def child (r : Request) : ByteView :=
  ⟨r.view.region,if r.count.toNat = 0 then r.view.start else r.view.start + r.first.toNat,r.count.toNat⟩
def args (r : Request) : Slots := #[Bytes.view r.view,word r.first,word r.count,word r.value]
def after (r : Request) := paint r.child r.mem (fun _ => r.value.toUInt8)
def spec (r : Request) : Call :=
  let ok := decide (r.route=.ready)
  ⟨r.args,r.mem,r.policy,r.count.toNat,ok,r.args,if ok then r.after else r.mem⟩

theorem window (r : Request) :
    r.view.window r.first.toNat r.count.toNat = if r.fits then some r.child else none := by
  unfold ByteView.window fits child
  by_cases h : r.first.toNat+r.count.toNat ≤ r.view.length <;> simp [h,Nat.not_lt.mpr,gt_iff_lt]

theorem backed (r : Request) (fit : r.fits) : Backed r.mem r.child := by
  by_cases e : r.count.toNat=0
  · exact .inl e
  unfold fits at fit
  have v := r.valid.nonempty (i:=0) (by omega)
  refine .inr ⟨v.1,?_,v.2.2⟩
  have bound := v.2.1
  simp only [child,if_neg e];omega

theorem edited (r : Request) (fit : r.fits) : Edited r.child r.mem r.after (fun _ => r.value.toUInt8) :=
  painted (r.backed fit) r.external _
end Request

abbrev Input := Sample Request.route
theorem value (r : Input k) : decide (r.val.value≤255) = decide (k≠.wide) := by
  have e := r.property
  unfold Request.route at e
  split at e
  · split at e <;> simp_all [←e]
  · simp_all [←e]
theorem inside (r : Input .ready) : r.val.fits := by
  have e := r.property
  unfold Request.route at e
  split at e <;> simp_all
theorem outside (r : Input .outside) : ¬r.val.fits := by
  have e := r.property
  unfold Request.route at e
  split at e <;> simp_all

def selected (x : Input .ready) : Edit.Request :=
  ⟨x.val.child,x.val.mem,x.val.policy,x.val.value.toUInt8,x.val.backed (inside x),x.val.external,UInt64.toNat_lt _⟩

end Vive.Core.Reference.Library.Bytes.Fill
