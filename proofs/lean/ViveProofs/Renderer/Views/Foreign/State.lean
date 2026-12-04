-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Foreign.Outputs
import ViveProofs.Renderer.Views.Loans.Anchors

/-! The update from a typed external service carries only initialized
    word stages. It preserves each existing descriptor and cannot
    introduce an address into the provider’s private frame. -/
namespace ViveProofs.Renderer.Views.Foreign
open Vive Core Reference
open Native.ViewC.Foreign (Catalog Adapter Direct Covers profile supported)
open Core.Native.ScalarC.Hosted (Port ports positions Writes produce)
open C.Views.Foreign (Handler Input Output normalize canonical)
open FrameOccupancy.Composition (Inputs)
variable {reg : Catalog} {p : Checked} {ds texts : List String} {q : CheckedProc} {sym : String}
variable {args : Slots} {values : C.Views.Slots} {m : Memory} {i : Nat}

variable {h : Handler} {r : C.Scalar.Foreign.Reply}

private theorem inherited (len : values.size = h.params.length)
    (hit : (h.updated values r)[i]? = some (some v)) (other : ∀ n, v ≠ .word n) :
    values[i]? = some (some v) := by
  have ix : i < h.params.length := by simpa [Handler.updated] using (Array.getElem?_eq_some_iff.mp hit).1
  simp [Handler.updated,ix] at hit
  split at hit
  · obtain ⟨n,_,eq⟩ := Option.map_eq_some'.mp hit
    exact (other n eq.symm).elim
  · have valid : i < values.size := len.symm ▸ ix
    rw [Array.getElem?_eq_getElem valid,←getElem!_pos values i valid,hit]

theorem permissions_after (len : values.size = h.params.length) :
    Group.Within (footprint h.params (h.updated values r)) (footprint h.params values) := by
  rintro a j ⟨k,d,form,get,ok⟩
  exact ⟨k,d,form,inherited len get (fun _ bad => by cases bad),ok⟩

theorem no_local (len : (C.Views.inherit values).size = h.params.length) (i k : Nat) (v : UInt64) (arg : i < h.params.length) :
    (h.updated (C.Views.inherit values) r)[i]! ≠ some (.loan (some k) v) := by
  intro bad
  have ix : i < (h.updated (C.Views.inherit values) r).size := by simpa [Handler.updated] using arg
  rw [getElem!_pos (h.updated (C.Views.inherit values) r) i ix] at bad
  have got : (h.updated (C.Views.inherit values) r)[i]? = some (some (.loan (some k) v)) := by rw [Array.getElem?_eq_getElem ix,bad]
  exact Loans.incoming values (inherited len got (fun _ wrong => by cases wrong))

open Native.ViewC.Foreign (Binding)
variable {f : Native.ViewC.Group.Member p texts} (b : Binding reg ds f loc q xs ws y n)

abbrev passed (s : Slots) := Native.Transfers.enter s b.plan.plan

theorem retains (len : (passed b args).size = q.decl.args.length) :
    Native.Transfers.Holds (Native.Transfers.demands xs b.plan.plan) (passed b args) (answer q (passed b args) r) := by
  unfold answer
  rw [Hosted.produced]
  have used := b.plan.retention.staged (staged := Native.ScalarC.Hosted.staged q.decl.args.length r) (ok := r.ok)
    b.adapter.selected (by simp [b.adapter.external]) len
  exact ⟨used.1,fun j chosen => used.2 j (b.plan.retention.seed (List.mem_map_of_mem chosen))⟩

theorem staged (len : (passed b args).size = q.decl.args.length) :
    Native.ViewC.Group.Staged p q.decl (passed b args) r.ok (answer q (passed b args) r) :=
  ⟨q,b.adapter.selected,rfl,by rw [b.adapter.external]; rfl,len,_,Hosted.produced _ _ r⟩

end ViveProofs.Renderer.Views.Foreign
