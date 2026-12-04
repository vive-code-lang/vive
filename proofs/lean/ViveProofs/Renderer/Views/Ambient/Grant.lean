-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ambient.Contract
import ViveProofs.Renderer.Floating.Hosted.Grant
import ViveProofs.Renderer.Views.Foreign.Contract

/-! A grant to a mixed numerical/byte provider preserves the
    corresponding by-value inputs through each optimizer path. -/
namespace ViveProofs.Renderer.Views.Ambient
open Vive Core Native Reference
open ViewC.Ambient

open Vive.Compiler.Optimization (Assumptions)

theorem supplies_values (known : Covered p) (env : C.Views.Ambient.Services σ)
    (sup : ViewC.Foreign.Supplies (ViewC.Foreign.catalog p) env.external) :
    Provider.Supplies p (serve (ViewC.Foreign.catalog p) env) (Assumptions.byValue.grant p) := by
  intro name q leaf found native args m st out final reply
  cases leaf <;> try contradiction
  case external sym =>
    exact Foreign.supplies_values known.1 sup name q _ found native args m st out final reply
  case ambient op =>
    have hit : p.procs.find? (·.decl.name == name) = some q := by
      unfold Machine.findProc at found
      split at found
      · rename_i h
        cases found
        simpa using h
      · contradiction
    have sh := known.2 _ (List.mem_of_find?_eq_some hit)
    obtain ⟨ins,outs,_,_,profile,valid,fit,rfl,rfl⟩ := Renderer.Floating.Hosted.serves_rows reply
    simp only [declared,FloatingC.Hosted.Declared,native,profile] at sh
    exact Renderer.Floating.Hosted.row_grant (sh _ List.mem_cons_self) valid fit

end ViveProofs.Renderer.Views.Ambient
