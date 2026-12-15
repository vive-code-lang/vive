-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Forms
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Children.Lower

/-! The inlet that selects the specialized worker derives the
    source call under the checked operand and edge grammars. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line ProcedureScope Record nameArg)
open Vive.Core.ExclusiveSlices (Child Names EditTargets children editOwner lowerLine)
namespace Children
open Forms (Linked Inputs Suffix)
open Grammar (Rules)

def Arguments (g : Rules) (r : Request) :=
  CoreSyntax.StorageOp.OperandName r.parent ∧ (∀ k ∈ r.access.bounds, Index k) ∧
    ∃ inputs suffix_, r.rest = inputs ++ suffix_ ∧ Inputs g inputs ∧ Suffix suffix_

private theorem start {r : Request} (linked : Linked g) (t : Written g Forms.target [r.target]) (owner : CoreSyntax.StorageOp.OperandName r.parent)
    (bounds : ∀ k ∈ r.access.bounds, Index k) (args : Inputs g inputs) :
    Written g Forms.child ([r.access.op,r.target,r.parent] ++ r.access.bounds ++ inputs) := by
  have root := Written.one ((operandName_iff (g:=g)).mpr ⟨_,rfl,owner⟩)
  have rest := args.written
  cases req : r.access with
  | split k | edit k =>
    have value := linked.idx (bounds k (by simp [req,Access.bounds]))
    have op : Written g Forms.single [r.access.op] := by
      rw [req]
      first | exact (Written.lit "split.call").left | exact (Written.lit "edit.call").right
    have core := (op.seq (t.seq (root.seq (value.seq rest)))).grant (linked.rules "storage-child" Forms.task (by simp [Forms.requirements]))
    simpa [req,Access.bounds] using core
  | window a b =>
    have x := linked.idx (bounds a (by simp [req,Access.bounds]))
    have y := linked.idx (bounds b (by simp [req,Access.bounds]))
    exact ((Written.lit "window.call").seq (t.seq (root.seq (x.seq (y.seq rest))))).grant
      (linked.rules _ _ (by simp [Forms.requirements,Forms.window]))
  | ranges a b c d =>
    have terms : ∀ x ∈ [a,b,c,d], Written g Forms.index [x] := by
      intro x m
      exact linked.idx (bounds x (by simpa [req,Access.bounds] using m))
    simp only [List.forall_mem_cons] at terms
    obtain ⟨x,y,z,w,_⟩ := terms
    exact ((Written.lit "ranges.call").seq (t.seq (root.seq (x.seq (y.seq (z.seq (w.seq rest))))))).grant
      (linked.rules _ _ (by simp [Forms.requirements,Forms.ranges]))

theorem Arguments.written (linked : Linked g) (h : Arguments g r) (target : Types.NameArgs r.target name args) :
    Written g Forms.call r.words := by
  obtain ⟨owner,bounds,inputs,suffix_,e,xs,edge⟩ := h
  rw [Request.words,e,←List.append_assoc]
  exact ((start linked (linked.target target) owner bounds xs).seq (edge.written linked.edge)).grant
    (linked.rules _ _ (by simp [Forms.requirements]))

theorem checked (linked : Linked g) (inputs : Arguments g r) (shape : (line : Line).words = r.words)
    (read : lowerLine records scope ids edits n d spans line = .ok out) :
    Written g Forms.call line.words ∧ Result records scope ids edits n d spans line r out := by
  have h := (lower_iff shape).mp read
  refine ⟨?_,h⟩
  obtain ⟨_,_,_,⟨_,_,parsed,_⟩,_⟩ := h
  rw [shape]
  exact inputs.written linked parsed

end Children

end ViveProofs.CoreSyntax.Ebnf.StorageCall
