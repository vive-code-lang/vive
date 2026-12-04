-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Foreign.Routing
import ViveProofs.Renderer.Hosted.Adapter

/-! The source oracle retains typed descriptors on both exits.
    The host initializes precisely the promised stages, supplying
    the optimizer’s typed frame and by-value hypotheses. -/
namespace ViveProofs.Renderer.Views.Foreign
open Vive Core Reference
open Native.ViewC.Foreign (Catalog Adapter Direct Covers profile supported)
open Core.Native.ScalarC.Hosted (Port ports positions Writes produce)
open C.Views.Foreign (Handler Input Output normalize canonical)
open FrameOccupancy.Composition (Inputs)
variable {reg : Catalog} {p : Checked} {ds texts : List String} {q : CheckedProc} {sym : String}
variable {args : Slots} {values : C.Views.Slots} {m : Memory} {i : Nat}

open Native.ViewC.Foreign (Supplies oracle)
variable {d : Proc} {host : C.Views.Foreign.Host σ}

theorem stage (ok : Direct d) (a : Slot) (mem : a ∈ d.args) (empty : a.live = false) : a.ty = .word := by
  have use_ := List.all_eq_true.mp ok.1 a mem
  simpa [supported,empty] using use_

theorem seen (cover : Covers reg p) (found : Machine.findProc p name = .ok q)
    (native : q.decl.nativeLeaf = some (.external sym)) (entry : reg sym = some ps) :
    ps = profile q.decl ∧ Direct q.decl := by
  have h := cover q (List.mem_of_find?_eq_some (Provider.resolved found))
  simpa [Native.ViewC.Foreign.Consistent,native,entry] using h

theorem supplies_values (coverage : Covers reg p) (sup : Supplies reg host) :
    Provider.Supplies p (oracle reg host) (Vive.Compiler.Optimization.Assumptions.byValue.grant p) := by
  intro name q leaf found native args m st out state reply
  cases leaf <;> try contradiction
  case external sym =>
    obtain ⟨ps,r,known,ran,rfl⟩ := reply
    have writes_ := (sup.writes known ran).1
    obtain ⟨rfl,valid⟩ := seen coverage found native known
    change FrameOccupancy.Composition.Supply p.records q.decl args _ (produce (ports q.decl) args r.words) ∧
      Compiler.Optimization.ByValue q.decl args _ (produce (ports q.decl) args r.words)
    rw [Hosted.produced]
    have sent := Hosted.written_of (records := p.records) (stage valid) writes_
    exact ⟨fun init => sent.ownership valid.2.1 (.start init),Hosted.commit_byValue⟩

end ViveProofs.Renderer.Views.Foreign
