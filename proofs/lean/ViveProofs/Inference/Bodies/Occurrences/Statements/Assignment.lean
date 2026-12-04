-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.State

/-! An assignment records the target and checks
    the replacement under the same type. The
    destination demand identifies its nominal type. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

private theorem assigned (ok : Parser.Reads (Blocks.Assign.commit n e i) q y z) (σ) :
    Wrote q z σ (save e ++ demand (σ i)) := by
  obtain ⟨_,_,s,tail⟩ := (reads_bind ..).mp ok
  obtain ⟨_,_,r,h⟩ := (reads_bind ..).mp tail
  cases h
  exact (stored s σ).then (require r σ)

private theorem valid (ok : Parser.Reads (Blocks.Assign.replace n e l) q y z) :
    Parser.Reads (Blocks.Assign.source n e l) q y z := by
  unfold Blocks.Assign.replace at ok
  split at ok
  · cases ok
  · exact ok

theorem replacement (nr : Blocks.NoRecords env) (form : Term plan.allowed e) : One plan env (.assign n e) := by
  intro q lead y z ctx eq ok σ m
  rw [Blocks.Assign.assign_eq] at ok
  obtain ⟨l,u,find,tail⟩ := (reads_bind ..).mp ok
  have got := lookup_defines ctx.context.ready n
  unfold Parser.Reads at find
  rw [find] at got
  obtain ⟨_,fetch⟩ := got
  obtain ⟨v,b,step,store_,delta,_⟩ := Blocks.Assign.start fetch.state.ready n e l
  have last := valid tail
  unfold Parser.Reads at last
  rw [step] at last
  obtain ⟨x,r,read,finish_⟩ := (reads_bind ..).mp last
  have pass := Reader.given (reader form) (ctx.context.after (Conversions.erased (fetch.state.then delta)))
    (Nat.lt_of_lt_of_le fetch.result delta.size) read
  obtain ⟨_,data⟩ := pass.growth
  have state := (Conversions.erased (fetch.state.then delta)).then data
  obtain ⟨_,act,keep,move,_⟩ := Blocks.Assign.finish data.ready ((state.env.trans eq).symm ▸ nr) n e l b x
  unfold Parser.Reads at finish_
  rw [act] at finish_
  have preserved : Persistence.Preserving (Blocks.Assign.commit n e l.var) := by unfold Blocks.Assign.commit; retains_types
  have old := move.preserves σ (rewind finish_ m preserved)
  obtain ⟨_,src,w⟩ := pass.paints σ old
  rw [pass.expected old,table_eq (fetch.state.then delta).same.signatures] at src
  have init := (lookup find σ).2
  have got := init.then ((compressed store_ σ).enter w)
  exact ⟨_,.assign src,got.then ((compressed keep σ).enter (assigned finish_ σ))⟩

end ViveProofs.Inference.Bodies.Occurrences.Statements
