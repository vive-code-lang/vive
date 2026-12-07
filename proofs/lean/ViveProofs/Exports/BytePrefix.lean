-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.ByteFields.Prefix
import ViveProofs.Renderer.Views.ABI.Linked

namespace ViveProofs.Exports.BytePrefix
open Vive.Core Reference Library
open Renderer.Views (Artifact)
open Renderer.Views.ABI (Caller Supplied Response linked linked_eq returns returns_more)
open Libraries.Authored.ByteFields.Prefix (Request spec)
open Vive.C.Views.Runtime (Environment Active)
open Vive.Compiler.Optimization (observed)

/-- A checked byte-view export calls the same worker as the padded
    prefix contract. Either result convention publishes the word
    only on success. A refusal preserves the entire caller heap. -/
theorem exported (a : Artifact req source name origin profile)
    (impl : Adapter.Implementation spec source a.original) (r : Request)
    {h : Caller} {env : Environment}
    (rt : Vive.C.Views.Runtime.Checked env.clang header) (contents : Active env h.bigEndian header)
    (macros : Vive.C.Scalar.Helpers) (ok : Supplied a.header.wrapper h r.mem)
    (args : h.logical a.header.wrapper.outputs.length = r.args none) :
    let invoke := fun fuel => linked a.product env header macros fuel h r.mem.regions
    let response := Response a.header.wrapper h (some (r.answer.isSome,(r.args r.answer).toList)) r.mem
    (∃ fuel reply heap, invoke fuel = .returned reply heap) ∧
      ∀ fuel reply heap, invoke fuel = .returned reply heap → response reply heap := by
  obtain ⟨slots,ran,out⟩ := impl.executes r
  have count := (ok.args.entry ok.admitted).original.1
  rw [args] at count
  have size : a.original.decl.args.length = 3 := count.symm
  have source_ : Renderer.Optimization.Completed source a.original r.policy
      (h.logical a.header.wrapper.outputs.length) r.mem
      (some (r.answer.isSome,(r.args r.answer).toList)) r.mem := by
    rw [args]
    refine ⟨_,_,ran,?_⟩
    rw [size]
    change observed 3 (.returned r.answer.isSome slots) = _
    change Prefix (r.args r.answer) slots at out
    simp only [observed,Option.some.injEq,Prod.mk.injEq,true_and]
    apply List.ext_getElem (by simp [Request.args])
    intro i hi _
    simp only [List.getElem_map,List.getElem_range,Array.getElem_toList]
    rw [out.read i (by simpa [Request.args] using hi),getElem!_pos]
  obtain ⟨fuel,b,ys,done,effect⟩ := returns a rt macros ok source_
  dsimp only
  simp only [linked_eq contents]
  refine ⟨⟨fuel,b,ys,done⟩,?_⟩
  intro k reply heap ret
  have left := returns_more a rt macros ok done (Nat.le_max_left fuel k)
  have right := returns_more a rt macros ok ret (Nat.le_max_right fuel k)
  cases left.symm.trans right
  exact effect.publication

end ViveProofs.Exports.BytePrefix
