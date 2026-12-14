-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Grants
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Forms
import ViveProofs.CoreSyntax.Ebnf.Capability
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Variant.Branch

/-! Worker target names are known from the actual resolution
    of the generated calls. Lexical operands and exits suffice
    to derive the original parallel statement. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line Result)
open Vive.Frontend.Header (Resolve)
open Vive.Frontend.Body (appendParallel resolveCall)
open Vive.Frontend (parallelInputs)
open Vive.Source (splitClause)
open Vive.Core.Result (bind_ok)
open Header (Split splitClause_iff)
namespace Parallel
open Forms (Linked Inputs)

private theorem Resolved.target (linked : Linked g) (ok : Resolved resolve params ln (.invoke ⟨name,binding,edge⟩,i) row) :
    Written g Forms.target [name] := by
  obtain ⟨_,⟨_,_,target,_⟩,_⟩ := ok
  exact linked.target target

theorem Produced.targets (linked : Linked g) (ok : Produced resolve ln (plan p ln w) out) :
    Written g Forms.target [w.left.name] ∧ Written g Forms.target [w.right.name] := by
  obtain ⟨_,rs,_⟩ := ok
  unfold Plan.steps plan at rs
  dsimp only at rs
  cases rs with
  | cons _ rs =>
    cases rs with
    | cons l rs =>
      cases rs with
      | cons r _ => exact ⟨Resolved.target linked l,Resolved.target linked r⟩

def Cut (g : Grammar.Rules) (ws : List String) :=
  Inputs g ws ∨ ∃ xs ys, ws = xs ++ "-" :: ys ∧
    (∀ w ∈ xs, Protocol.CutWord w) ∧ (∀ w ∈ ys, Protocol.CutWord w)

theorem Cut.written (ok : Cut g ws) (linked : Linked g) : Written g Forms.workerCut ws := by
  rcases ok with args | ⟨xs,ys,rfl,l,r⟩
  · exact args.written.left
  have sides {words} (h : ∀ w ∈ words, Protocol.CutWord w) : Written g (.many (.token "CUT-CAPABILITY")) words :=
    Written.many fun w m => .one (side_iff.mpr ⟨w,rfl,h w m⟩)
  have empty_ : Written g Forms.emptyCut (xs ++ "-" :: ys) := (sides l).seq ((Written.lit "-").seq (sides r))
  exact (empty_.grant (linked.rules _ _ (by simp [Forms.requirements]))).right

def Arguments (g : Grammar.Rules) (w : Pair) :=
  Cut g w.left.args ∧ Cut g w.right.args ∧ ∀ label ∈ w.exits, Header.Name label

private theorem exits (labels : ∀ label ∈ (w : Pair).exits, Header.Name label) : Written g Forms.exits w.exits := by
  have h : ∀ s ∈ w.exits, Written g Forms.label [s] :=
    fun s m => .one (Variant.label.mpr ⟨s,rfl,labels s m⟩)
  simp only [Pair.exits,List.forall_mem_cons] at h
  obtain ⟨a,b,c,d,e,_⟩ := h
  exact a.seq (b.seq (c.seq (d.seq e)))

theorem Produced.written (linked : Linked g) (lex : Arguments g w) (ok : Produced resolve ln (plan p ln w) out) :
    Written g Forms.call ("parallel"::w.words) := by
  obtain ⟨l,r⟩ := ok.targets linked
  obtain ⟨xs,ys,labels⟩ := lex
  have finish := (Written.lit "->").seq (exits (g:=g) labels)
  have tail_ := (Written.lit "|").seq (r.seq ((ys.written linked).seq finish))
  have spell_ : Written g Forms.pair ("parallel"::w.words) := (Written.lit "parallel").seq (l.seq ((xs.written linked).seq tail_))
  have workers := spell_.grant (linked.rules "storage-workers" Forms.pair (by simp [Forms.requirements]))
  exact workers.grant (linked.rules _ _ (by simp [Forms.requirements]))

theorem checked (linked : Linked g) (lex : ∀ w, Layout args w → Arguments g w) (ok : appendParallel resolve p ln args = .ok q) :
    ∃ w, Layout args w ∧ Written g Forms.call ("parallel"::args) ∧ Produced resolve ln (plan p ln w) q := by
  obtain ⟨w,layout_,h⟩ := append_iff.mp ok
  refine ⟨w,layout_,?_,h⟩
  rw [(layout_iff.mp layout_).1]
  exact h.written linked (lex _ layout_)

end Parallel

end ViveProofs.CoreSyntax.Ebnf.StorageCall
