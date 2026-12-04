-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Tracking
import ViveProofs.Renderer.Views.Region.Publication
import Vive.Compiler.Correspondence.Regions.Stack

/-!
# Rejoining a caller after an accelerated activation

At the actual return site the typed and staged source evidence
joins the updated physical parameter prefix. Ordinary and
accelerated activations then use the same transfer plan to
restore the suspended caller or publish a root return.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open Native.ViewC.Group (Member Image)
open Native.ViewC.Region (Target recipe)
open C.Views.Region (Entry)
open Compiler.Correspondence.Region.Reference (stacked)
open Group (Current Stack Related)
open IEEE.Ambient (wordBits)
open Interleaving (Confined)
open ViveProofs.Arithmetic.Ambient.Region (visible)
variable {p : Checked} {q : CheckedProc} {policy : RunPolicy} {unit : C.TranslationUnit}
  {extra : Native.ViewC.Group.ExternalRule p unit.definitions}
  {cfg : Native.ViewC.Group.Fields p root} {im : Image p root sym unit cfg extra} {f : Member p unit.definitions}
  {mode : Option (Native.ViewC.Projection.Body cfg f)} {e : Entry whole f.worker.name}
  {m : Memory} {args : Slots} {c : C.Views.Slots} {env : C.Views.Ambient.Services σ} {registry : Native.ViewC.Foreign.Catalog}

private theorem leaving {pc : Nat} (fetch : q.code[pc]? = some (.ret ok)) :
    Machine.advance p policy ⟨q,pc,s⟩ ks m = .ok (stacked ks (.stop (.returned ok s) m)) := by
  cases ks <;> simp [Machine.advance,fetch,stacked,pure,Except.pure]
  rfl

variable (t : Target f e) (typed : Core.Typing.WellTyped p root notes)
  (cur : Current im notes policy scope m f origin 0 (entrySlots f.proc args) c loc mode)
  (stack : Stack im notes policy scope m f origin ks ls) (area : Confined scope initMem m)
  (args_ : args = (recipe e.kernel.data).arguments (given args c m))
include t typed cur stack area args_

theorem resume {result : Machine.Stop} {v : IEEE.Raw e.kernel.data.p}
    (ran : Provider.Execution p policy (Native.ViewC.Ambient.serve registry env) (Machine.frame f.proc args) [] m st result m last)
    (returned_ : visible f.proc.decl.args.length result =
      ViveProofs.Arithmetic.Ambient.Region.result (recipe e.kernel.data) (given args c m) v) :
    Related im notes policy scope initMem (stacked ks (.stop result m))
      (C.Views.Program.leave true (C.Views.Region.published e.kernel c (wordBits v)) m.regions ls) := by
  cases result with
  | fault => contradiction
  | returned ok out =>
    have ⟨yes,eq⟩ := Machine.Stop.returned.inj returned_
    subst ok
    have existing : Position p root notes policy f.proc origin 0 (entrySlots f.proc args) := ⟨cur.typed,cur.history⟩
    obtain ⟨pc,ret,tracked⟩ := returned t typed (Group.dispatch im) (Group.concrete im) existing ran
    have arity : f.proc.decl.args.length = f.worker.params.length := f.endpoint.arity
    have size_ : args.size = f.worker.params.length := by
      rw [args_,ViveProofs.Arithmetic.Ambient.Region.length,ViveProofs.Arithmetic.Ambient.Region.arity t.source.code.aligned,arity]
    have effect : out.extract 0 f.worker.params.length = args.set! e.kernel.data.output (some ((recipe e.kernel.data).outputs v)) := by
      unfold ViveProofs.Arithmetic.Ambient.Region.published at eq
      rw [←args_,arity] at eq
      exact eq
    have result_ : Group.Returning p root notes policy scope m f origin pc out (C.Views.Region.published e.kernel c (wordBits v)) :=
      ⟨tracked.typed,tracked.history,published cur.published size_ effect,normalized cur.normalized t.slots.2,
        remote cur.returning.remote _,(footprint_kept f.worker).trans cur.permits⟩
    obtain ⟨_,next,rel⟩ := Group.exiting typed result_ stack ret area
    rw [leaving ret] at next
    cases next
    exact rel

end ViveProofs.Renderer.Views.Region
