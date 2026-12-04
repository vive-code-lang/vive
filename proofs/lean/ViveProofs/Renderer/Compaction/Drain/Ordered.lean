-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Drain.Ordered
import ViveProofs.Renderer.Compaction.Drain.Ranges

/-! Reachability justifies the elided comparison at every entry of
the specialized reverse worker, including nested and sibling calls. -/
namespace ViveProofs.Renderer.Compaction.Drain
open Vive
open Core Core.Reference
open Core.Reference.Library.Rearrange (Input reversed reverseSteps)
open Compiler.Rendered.Compaction.Drain (Specialized Domain domain)
open C.Compaction.Rearrange (Pair Publishes Frame)
variable {l : Core.Native.Lowering} {b : C.Compaction.Buffer Core.Reference.Value}

def Reached (g : Core.Checked) (root : String) (q : Core.CheckedProc) (x : Input) :=
  ∃ caller initial, g.findProc? root = some caller ∧
    Provider.Arrival g x.policy (Compiler.Optimization.Assumptions.unrestricted.grant g)
      caller initial q (entrySlots q (Library.Rearrange.reverse x).args)

theorem Reached.ordered (entry : Reached g root q x) (known : domain g root q = some d) :
    d = .ordered ∧ x.first.toNat ≤ x.stop.toNat := by
  obtain ⟨caller,initial,found,at_⟩ := entry
  obtain ⟨mode,fact⟩ := Compiler.Rendered.Compaction.Drain.entered known found at_
  refine ⟨mode,fact x.first x.stop ?_ ?_⟩ <;>
    simp [entrySlots,Library.Rearrange.reverse,Library.Rearrange.Input.range,Library.Rearrange.Reverse.Range.args,
      readArg,liveAt,Array.getElem?_append,bind,Except.bind,pure,Except.pure]

theorem specializedReverse (r : Specialized g l root name) (x : Input)
    (path : Reached g root r.image.input.proc x ∨ Reached l.graph root r.proc x)
    (model : b.Models x.cap x.xs.toArray) (args : Pair s b x.first.toNat x.stop.toNat) :
  let call := Core.Reference.Library.Rearrange.reverse x
    let n := reverseSteps x
    call.runs g r.image.input.proc n ∧ ∃ out, Publishes r.image.worker r.image.lookup r.image.worker.entry s call.ok n out ∧
      Frame x.first.toNat x.stop.toNat b out ∧
      (if x.valid then out.Models x.cap (reversed x.xs x.first.toNat x.stop.toNat).toArray else out = b) :=
  reverseWhen r.image r.reverse_ x model args (fun _ =>
    path.elim (fun h => (h.ordered r.source).2) (fun h => (h.ordered r.native_).2))

end ViveProofs.Renderer.Compaction.Drain
