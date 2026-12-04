-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.PublicDomains.Report
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Words

/-!
# Public word projection of a lexical resource result

A successful report read a returned frame. The complete
copyable payload of a lexical owner worker occupies the suffix
of its role projection. Its words are the physical result
slots in order.
-/
namespace ViveProofs.Expressions.PublicDomains
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Lexical (Packet Shape Encoding ABI)
open Vive.Compiler.Correspondence.Lexical.Results (Holds)
open ViveProofs.Scheduling.Lexical


open Lexical.Owned.Exact (Projection)
open Lexical.Owned.Results (wrapped)

theorem successful {report : RunReport} (ran : HostEntry.Reported graph d stop final report regions)
    (ok : report.ok = true) : ∃ raw, stop = .returned true raw := by
  cases report
  have st := ran.status
  rw [ok] at st
  cases st
  exact ⟨_,rfl⟩

theorem projection {view : Lexical.Owned.Exact.Projection} {ws : Packet} (size : view.size = view.first+width)
    (eq : (view.project raw).toList.drop view.first = ws.map wrapped) : Lexical.emitted view.first width (some ws) raw := by
  have len : ws.length = width := by
    have := congrArg List.length eq
    simp [size] at this
    omega
  refine ⟨by simp [len],?_⟩
  intro i available
  have inside : i < ws.length := len.symm ▸ available
  have item := congrArg (fun (l : List (Option Value)) => l[i]?) eq
  have seen : (view.project raw)[view.first+i]? = some (some (.word ws[i])) := by
    simpa [getElem?_pos ws i inside,wrapped] using item
  have get : (view.project raw)[view.first+i]! = some (.word ws[i]) := by rw [CallInventory.value_eq_join,seen]; rfl
  have visible : view.contains (view.first+i) = true := by
    simp [Lexical.Owned.Exact.Projection.contains,size,available]
  rw [Lexical.Owned.Exact.Projection.slot,if_pos visible,CallInventory.value_eq_join] at get
  cases h : raw[view.first+i]? <;> simp [h,getElem?_pos ws i inside] at get ⊢
  exact get

end ViveProofs.Expressions.PublicDomains
