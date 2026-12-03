-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Node

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Prefix (Demand Values targets finalJob)
open Reply (Buffer Outcome signature)
open Partition (Tree Parts Inputs original)

variable {jobs : List Demand} {fore : Option Demand}

/-- Every completed history of the partition chain gives a lexical
    receipt. For a helper inside another call, identify the exact
    ready return through which that receipt will reach the caller. -/
theorem delivers {tree : Tree p dir (targets jobs) (finalJob fore) q n}
    (chain : Reply.Chain tree (jobs.map signature) (fore.map signature) buf)
    (parts : Parts dir root pivots windows last) (bound : root.length < UInt64.size)
    (inputs : Inputs (targets jobs) (finalJob fore) n root args pivots)
    (sent_ : Sent v (jobs ++ fore.toList) tree args)
    (h : Part p path log (.active (original q args stack banks saved)) finish) :
    (Batch.mk jobs fore windows last).delivered p v log path buf (original q args stack banks saved) root finish := by
  induction jobs generalizing q n buf path root pivots windows last args stack banks saved finish with
  | nil =>
    have len := inputs.count
    cases pivots <;> simp [targets] at len
    cases parts
    cases fore with
    | none =>
      cases tree with | idle at_ =>
      cases chain
      refine ⟨fun bad => (bad rfl).elim,fun empty => ?_⟩
      have tag := (h.terminal empty at_).1
      rw [tag]
      exact ⟨by simp [Coded,Buffer.empty],.idle⟩
    | some d =>
      cases tree with | front name =>
      cases chain with | front abi =>
      exact ⟨fun bad => (bad rfl).elim,fun empty => ⟨by simp [Coded,Reply.Signature.buffer],
        .foreground ⟨empty,⟨name,rfl,Partition.entered (inputs.storage _ rfl)⟩,sent_.front,abi⟩ h⟩⟩
  | cons d ds ih =>
    cases tree with | more g who receives moves cuts tail =>
    cases chain with | node _ abi sub result =>
    have len := inputs.count
    cases pivots with
    | nil => simp [targets] at len
    | cons pivot pivots =>
      obtain ⟨rest,width,rfl⟩ := inputs.extract
      cases width
      cases parts with
      | @child _ _ _ views _ fit next =>
        obtain ⟨bank,dispatch⟩ := Part.enter g bound fit h
        apply ready_delivered
        refine node (worker := d) (batch := ⟨ds,fore,views,last⟩) result ?_ ?_ dispatch
        · exact fun _ => ⟨rfl,⟨who,rfl,Partition.entered (g.childWindow receives)⟩,sent_.first,abi⟩
        · intro lb done rem
          exact (ih sub next (Nat.lt_of_le_of_lt (Partition.remainder fit) bound)
            (Inputs.next g moves cuts inputs) sent_.next rem).2 rfl

end Vive.Compiler.Correspondence.Tasks.History
