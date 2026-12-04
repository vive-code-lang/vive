-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Tracking
import ViveProofs.Renderer.Views.Region.Answers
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
open Native.ViewC.Region (CheckedBody)
open C.Views.Region (Routine Completion)
open Compiler.Correspondence.Region.Reference (stacked)
open Group (Current Stack Related)
open IEEE.Ambient (wordBits)
open Interleaving (Confined)
open ViveProofs.Arithmetic.Ambient.Region (visible)
variable {p : Checked} {q : CheckedProc} {policy : RunPolicy} {unit : C.TranslationUnit}
  {extra : Native.ViewC.Group.ExternalRule p unit.definitions}
  {cfg : Native.ViewC.Group.Fields p root} {im : Image p root sym unit cfg extra} {f : Member p unit.definitions}
  {mode : Option (Native.ViewC.Projection.Body cfg f)} {r : Routine}
  {m : Memory} {args : Slots} {c : C.Views.Slots} {env : C.Views.Ambient.Services σ} {registry : Native.ViewC.Foreign.Catalog}

private theorem leaving {pc : Nat} (fetch : q.code[pc]? = some (.ret ok)) :
    Machine.advance p policy ⟨q,pc,s⟩ ks m = .ok (stacked ks (.stop (.returned ok s) m)) := by
  cases ks <;> simp [Machine.advance,fetch,stacked,pure,Except.pure]
  rfl

variable (t : CheckedBody f r) (typed : Core.Typing.WellTyped p root notes)
  (cur : Current im notes policy scope m f origin 0 (entrySlots f.proc args) c loc mode)
  (stack : Stack im notes policy scope m f origin ks ls) (area : Confined scope initMem m)
  (size : args.size = f.worker.params.length)
include t typed cur stack area size

theorem resume {result : Machine.Stop} {answer : Completion}
    (ran : Provider.Execution p policy (Native.ViewC.Ambient.serve registry env) (Machine.frame f.proc args) [] m st result after last)
    (reply : Reply f r args c m (visible f.proc.decl.args.length result) after answer) :
    Related im notes policy scope initMem (stacked ks (.stop result after))
      (C.Views.Program.leave true (C.Views.Region.published r.output c answer.word) answer.heap ls) := by
  obtain ⟨value,seen,held⟩ := reply.answer
  cases result with
  | fault => contradiction
  | returned ok out =>
    have ⟨yes,eq⟩ := Machine.Stop.returned.inj seen
    subst ok
    have existing : Position p root notes policy f.proc origin 0 (entrySlots f.proc args) := ⟨cur.typed,cur.history⟩
    obtain ⟨pc,ret,tracked⟩ := returned t typed (Group.dispatch im) (Group.concrete im) existing ran
    have arity : f.proc.decl.args.length = f.worker.params.length := f.endpoint.arity
    rw [arity] at eq
    have edit := reply.edits.weaken cur.permits
    let current : Current im notes policy scope after f origin 0 (entrySlots f.proc args) c loc mode :=
      {cur with storage := cur.storage.after edit}
    have result_ : Group.Returning p root notes policy scope after f origin pc out (C.Views.Region.published r.output c answer.word) :=
      ⟨tracked.typed,tracked.history,published current.published size eq held,normalized cur.normalized reply.narrow,
        remote cur.returning.remote _,(footprint_kept f.worker).trans cur.permits⟩
    obtain ⟨_,next,rel⟩ := Group.exiting typed result_ (stack.after edit) ret (area.trans edit)
    rw [reply.heap]
    rw [leaving ret] at next
    cases next
    exact rel

end ViveProofs.Renderer.Views.Region
