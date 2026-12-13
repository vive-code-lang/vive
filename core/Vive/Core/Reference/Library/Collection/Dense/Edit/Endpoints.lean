-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Edit.Model
import Vive.Core.Reference.Library.Collection.Replacement
import Vive.Core.Reference.Library.Collection.Compacting.Plan
import Vive.Core.Reference.Library.Collection.Delegate

namespace Vive.Core.Reference.Library.Collection.Dense.Edit
open Compacting.Plan (edit buf lo hi)
open Adapter (Diagram)

private def pop : Contract :=
  let args := [some buf,none]
  let back := edit .pop buf
  ⟨args,.branch (.edit back) (success [some back.revised,some back.removed]) (refuse args)⟩
private def swap : Contract :=
  let args := fill [buf,bits lo,bits hi]
  let changed := edit .swap buf lo (bits hi)
  ⟨args,.branch (.edit changed) (success (fill [changed.revised,bits lo,bits hi])) (refuse args)⟩

def Request.input (r : Request) : Collection.Input where
  store s := match s.kind with | .buffer => (r.cap,r.items) | f => Store.blank f
  scalar name := if name = "first" then r.first else r.second
  mem := r.mem
  policy := r.policy
  object _ := default

open Sequence (revised removed decided)

theorem pop_exact (r : Request) : pop.spec r.input = r.pop := by
  have picked : (edit .pop buf).result r.input = Mutation.Edit.pop.perform (.buffer r.cap r.items) 0 (.word 0) := rfl
  cases last : r.items.back? <;>
    simp [pop,Request.pop,Contract.spec,Contract.answer,Diagram.eval,revised,removed,decided,picked,
      Mutation.Edit.perform,last,Mutation.return_,Mutation.keep,success,refuse,interpret] <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem swap_exact (r : Request) : swap.spec r.input = r.swap := by
  have picked : (edit .swap buf lo (bits hi)).result r.input =
      Mutation.Edit.swap.perform (.buffer r.cap r.items) r.i (.word r.second) := rfl
  by_cases a : r.i < r.items.size <;> by_cases b : r.j < r.items.size <;>
    simp [swap,Request.swap,Contract.spec,Contract.answer,Diagram.eval,decided,revised,picked,
      Mutation.Edit.perform,IndexedBuffer.swap,a,b,Mutation.return_,Mutation.keep,success,refuse,interpret,fill] <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def pop? [DecidableEq Instr] := Delegate.lift Request.pop Request.input pop_exact
def swap? [DecidableEq Instr] := Delegate.lift Request.swap Request.input swap_exact
end Vive.Core.Reference.Library.Collection.Dense.Edit
