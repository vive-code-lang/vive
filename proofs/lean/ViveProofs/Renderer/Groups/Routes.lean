-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Group.Routes
import ViveProofs.Renderer.Workers.Parameters
import Vive.Core.Reference.SlotTransfer

/-! Evidence for each source actual and its physical C argument. -/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Group
open ScalarC.Workers (binding)
variable {p : Checked} {texts : List String} {notes : Typing.Notes} {types : List Ty}
variable {b : Bridge p texts} {claims : List Transfers.Formal} {i j : Nat} {s : Slots}

theorem indexedMember (f : Member p texts) : Indexed f.worker := indexed_definition f.definition

structure Route (b : Bridge p texts) (notes : Typing.Notes) (claims : List Transfers.Formal) (i j : Nat) where
  source : Variable
  target : Variable
  slot : Slot
  parent : binding b.caller.worker i = some source
  child : b.callee.worker.params[j]? = some target
  decl : b.callee.proc.decl.args[j]? = some slot
  same : source.ty = target.ty
  actual : b.site.args[j]? = some ⟨source.place,target.pointer⟩
  live : (slot.live || !target.pointer) → Typing.Holds (b.mask notes b.pc) i true
  retains : target.pointer = false → (b.callee.key.1,j) ∈ claims
  reference : b.site.referent b.caller.worker.address (b.caller.worker.address source.place) =
    if target.pointer then some j else none

theorem route (valid : b.Valid notes claims types) (pos : b.args[j]? = some i) :
    Nonempty (Route b notes claims i j) := by
  have spec := valid.2.2.2.2.1 (i,j) (List.mem_zipIdx_iff_getElem?.mpr pos)
  unfold Bridge.Route at spec
  split at spec
  · rename_i x y z px py pz
    obtain ⟨same,args,live,retains,ref⟩ := spec
    exact ⟨⟨x,y,z,px,py,pz,same,args,live,retains,ref⟩⟩
  · contradiction

theorem arity (valid : b.Valid notes claims types) : b.args.length = b.callee.worker.params.length :=
  valid.2.2.1

theorem routeAt (valid : b.Valid notes claims types) (inside : j < b.callee.worker.params.length) :
    ∃ i, b.args[j]? = some i ∧ Nonempty (Route b notes claims i j) := by
  have bound : j < b.args.length := (arity valid).symm ▸ inside
  have pos := getElem?_pos b.args j bound
  exact ⟨_,pos,route valid pos⟩

theorem atExit (valid : b.Valid notes claims types) (ok : Bool) : Bridge.Exit b notes types ok := by
  cases ok
  · exact valid.2.2.2.2.2.2
  · exact valid.2.2.2.2.2.1

theorem returns_at {f : Member p texts} (pc : Nat) (where_ : pc ∈ f.pcs) (hit : f.proc.code[pc]? = some (.ret ok)) :
    returns (f : Member p texts) ok := by
  exact List.any_eq_true.mpr ⟨pc,where_,by simp [hit]⟩

export SlotTransfer (actuals prepare actuals_size actuals_slot entered_slot restored outside received)

end ViveProofs.Renderer.Groups
