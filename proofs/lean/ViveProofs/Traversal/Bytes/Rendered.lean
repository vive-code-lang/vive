-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal.Bytes.Rendered.Input

/-! # Scoped traversal through its emitted public C function

    The source model uses the original bytes to find the first
    interrupting iteration. `Certificate.exec` follows the captured
    Surface and Core inputs through the linked worker group and ABI
    publication. It identifies every resulting input byte, including
    edits made before a scalar trap and the recovery write of 201.
    The public status distinguishes a trap from a typed error. The
    typed result consists of its tag and value in declaration order.

    The inputs use the public numeric domains and a live parent
    view shorter than 64 bytes. The C call uses the matching host
    allocation and admitted ranges, including live result objects
    for the pointer ABI. -/
namespace ViveProofs.Traversal.Bytes.Rendered
open Vive Vive.Core Reference Library.Bytes
open Renderer.Views
open C.Views (Admitted Heap Descriptor)
open ABI (Caller)
open Walk (Request)
variable {h : Caller} {x : Request} {d : Descriptor}

def resultWords : Except UInt64 UInt64 → List UInt64
  | .ok v => [0,v]
  | .error e => [1,e]

variable (c : Certificate snap req root)

private theorem outputSize (x : Request) (ans : Option (Except UInt64 UInt64)) :
    (x.slots ans).size = c.artifact.original.decl.args.length := by
  rw [c.arity]
  cases ans with
  | none => rfl
  | some atom => cases atom <;> rfl

private theorem lanes (x : Request) (ans : Option (Except UInt64 UInt64)) :
    (if ans.isSome then some (ABI.fields c.wrapper (x.slots ans).toList) else none) = ans.map resultWords := by
  unfold ABI.fields
  rw [c.count,c.outputs]
  cases ans with
  | none => rfl
  | some atom => cases atom <;> rfl

private theorem contents (input : Input h x d) (adm : Admitted h.addresses c.wrapper.regions)
    (out : ABI.Response c.wrapper h seen (Walk.Public.final x) reply heap) (i : UInt64) (hit : i.toNat < x.view.length) :
    d.load? heap i = some (Walk.Public.contents x i.toNat) := by
  have held := (input.valid c adm).holds
  rw [input.location] at held
  cases held with
  | view enc _ =>
    have fit : i.toNat < (h.view 0).len.toNat := by simpa [input.view,enc.length] using hit
    have same := out.load adm c.member fit
    rw [input.view] at same
    have edit := Walk.Public.edited x
    rw [same,enc.read (edit.confined.valid x.valid) hit,edit.atIndex _ hit]

variable (runtime : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
variable (input : Input h x d) (adm : Admitted h.addresses c.wrapper.regions)
variable (dest : ABI.Destinations c.wrapper h x.mem.regions)
include runtime input adm dest

theorem Certificate.exec :
    ∃ fuel reply heap, ABI.run c.artifact.product clang header macros fuel h x.mem.regions = .returned reply heap ∧
      ABI.Answer c.wrapper h x.mem (Walk.Public.final x) ((Walk.Public.result x).map resultWords) reply heap ∧
      ∀ i : UInt64, i.toNat < x.view.length → d.load? heap i = some (Walk.Public.contents x i.toNat) := by
  have model := (c.model.exec x (Nat.le_refl _)).1
  have src := completed_prefix (outputSize c x _) model
  rw [←input.logical c] at src
  obtain ⟨fuel,reply,heap,ran,effect⟩ := ABI.returns c.artifact runtime macros (input.supplied c adm dest) src
  have response := effect.answer adm
  rw [lanes c x] at response
  exact ⟨fuel,reply,heap,ran,response,contents c input adm effect.publication⟩

/-- A scalar trap leaves the model's written prefix in place and
    preserves the complete caller-owned pointer result vector. -/
theorem Certificate.trapped (trap : x.result = none) :
    ∃ fuel, ABI.run c.artifact.product clang header macros fuel h x.mem.regions =
      .returned (ABI.decline c.wrapper) x.final.regions ∧
      (c.wrapper.byValue = false → ∀ i < 2, h.read i x.final.regions = h.read i x.mem.regions) := by
  obtain ⟨fuel,reply,heap,ran,out,_⟩ := c.exec runtime macros input adm dest
  obtain ⟨status,final⟩ := Walk.Public.trap x trap
  simp only [status,final,Option.map_none,ABI.Answer,c.outputs] at out
  obtain ⟨rfl,rfl,kept⟩ := out
  exact ⟨fuel,ran,kept⟩

end ViveProofs.Traversal.Bytes.Rendered
