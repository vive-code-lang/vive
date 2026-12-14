-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Grammar

/-! A fork partitions the caller inputs. The right worker
    receives the remaining formals. Both workers must succeed
    for the authored success edge, and dispatch is total. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line Result)
open Vive.Frontend.Header (Resolve)
open Vive.Frontend.Body (appendParallel resolveCall)
open Vive.Frontend (parallelInputs)
open Vive.Source (splitClause)
open Vive.Core.Result (bind_ok)
open Header (Split splitClause_iff)
namespace Parallel
open Vive.Frontend.Body (appendStatement)
open Vive.Std.Primitives (grantCut?)

theorem direct (src : (ln : Line).words = "parallel"::args) :
    appendStatement resolve records p ln = .ok out ↔ ∃ w, Layout args w ∧ Produced resolve ln (plan p ln w) out := by
  simp only [appendStatement,src,append_iff]

def binding (actuals : List String) := Vive.Source.Call.parse (Vive.Source.Call.given actuals)

def fork (p : Proc) (left right : String) (inputs : List String) (yes no : String) : Pair :=
  let xs := (binding inputs).operands.getD []
  let ys := (p.args.map (·.name)).filter (!xs.contains ·)
  ⟨⟨left,xs⟩,⟨right,ys⟩,yes,no,no,no,no⟩

def Spawn (resolve : Resolve) (p : Proc) (ln : Line) (left right : String) (ws : List String) (out : Proc) :=
  ∃ inputs yes no grants, Split "->" ws inputs [yes,no] ∧ grantCut? p.imports (binding inputs).grants = .ok grants ∧
    let site := {ln with grantCut := grants,totalFork:=true}
    ∃ w, Layout (fork p left right inputs yes no).words w ∧ Produced resolve site (plan p site w) out

private theorem words (p : Proc) (l r : String) (args) (yes no) :
    (fork p l r args yes no).words =
      let left := (Vive.Source.Call.parse (Vive.Source.Call.given args)).operands.getD []
      let right := (p.args.map (·.name)).filter (!left.contains ·)
      [l] ++ left ++ ["|",r] ++ right ++ ["->",yes,no,no,no,no] := by
  simp [fork,binding,Pair.words,Worker.words,Pair.exits]

theorem fork_iff (src : (ln : Line).words = "fork"::l::r::"with"::ws) :
    appendStatement resolve records p ln = .ok out ↔ Spawn resolve p ln l r ws out := by
  rw [appendStatement,src]
  constructor
  · intro ok
    obtain ⟨⟨input,ends_⟩,split_,rest⟩ := bind_ok ok
    dsimp only at rest
    split at rest <;> try contradiction
    rename_i yes no
    obtain ⟨grants,cut,append⟩ := bind_ok rest
    refine ⟨input,yes,no,grants,splitClause_iff.mp split_,cut,?_⟩
    rw [words]
    exact append_iff.mp append
  · rintro ⟨inputs,yes,no,grants,split_,cut,ready⟩
    unfold binding at cut
    simp only [splitClause_iff.mpr split_,cut,bind,Except.bind]
    rw [words] at ready
    exact append_iff.mpr ready

end Parallel

end ViveProofs.CoreSyntax.Ebnf.StorageCall
