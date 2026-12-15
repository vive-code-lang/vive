-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Inputs
import ViveProofs.Renderer.Views.ABI.Results
import Vive.Core.Native.Transfers.Retention
import Vive.Core.Reference.Provider.Execution

namespace ViveProofs.Renderer.Views.ABI
open Vive Vive.Core Reference
open Native.Transfers (Retention)
open Renderer.Optimization (Completed)

/-- A captured word has the same value in the public observation. Follow
    the actual caller and all forwarded operands in the selected graph. -/
theorem captured {q : CheckedProc} {h : Caller} {ids : List Nat} (c : Retention p (ids.map (root,·)))
    (found : p.findProc? root = some q) (done : Completed p q policy (h.logical n) m (some (ok,raw)) final)
    (member : i ∈ ids) (input : h.inputs[i]? = some (.word v)) (here : raw[i]? = some x) :
    field raw i = v := by
  obtain ⟨_,out,run_,seen⟩ := done
  cases out with
  | fault _ => cases seen
  | returned flag values =>
    obtain ⟨_,path,_⟩ := Provider.Execution.history (Provider.closed_supplies p c.supply)
      (Provider.Execution.of_exec (host := ()) run_)
    have stays := c.kept path (c.seed (List.mem_map_of_mem member)) found
    obtain ⟨below,word⟩ := List.getElem?_eq_some_iff.mp input
    have start : (h.logical n)[i]? = some (some (.word v)) := by
      simp [Caller.logical,below,word,logical,List.getElem?_append_left]
    rw [entrySlots,Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp start).1] at stays
    have read : values[i]! = some (.word v) := by
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,stays,start]
    rw [←(Prod.mk.inj (Option.some.inj seen)).2] at here ⊢
    have bound : i < q.decl.args.length := by simpa using (List.getElem?_eq_some_iff.mp here).1
    simp [field,bound,read]

end ViveProofs.Renderer.Views.ABI
