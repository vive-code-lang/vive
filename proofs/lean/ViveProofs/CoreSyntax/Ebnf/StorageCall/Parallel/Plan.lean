-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Children.Typed
import ViveProofs.CoreSyntax.Header.Clauses

/-! Split at the first pipe and the following first arrow.
    The five exits refer to the two-worker outcomes in source
    order, followed by the refusal to start a worker. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line Result)
open Vive.Frontend.Header (Resolve)
open Vive.Frontend.Body (appendParallel resolveCall parallelCut)
open Vive.Frontend (parallelInputs)
open Vive.Source (splitClause Instruction Invocation)
open Vive.Core.Result (bind_ok)
open Header (Split splitClause_iff)
namespace Parallel

structure Worker where
  name : String
  args : List String

def Worker.words (w : Worker) := w.name :: w.args

structure Pair where
  left : Worker
  right : Worker
  both : String
  leftOnly : String
  rightOnly : String
  neither : String
  unstarted : String

def Pair.exits (w : Pair) := [w.both,w.leftOnly,w.rightOnly,w.neither,w.unstarted]

def Pair.words (w : Pair) := w.left.words ++ "|" :: (w.right.words ++ "->" :: w.exits)

def Layout (words : List String) (w : Pair) :=
  ∃ rest, Split "|" words w.left.words rest ∧ Split "->" rest w.right.words w.exits

theorem layout_iff : Layout words w ↔ words = w.words ∧ "|" ∉ w.left.words ∧ "->" ∉ w.right.words := by
  constructor
  · rintro ⟨_,⟨rfl,x⟩,rfl,y⟩; exact ⟨rfl,x,y⟩
  · rintro ⟨rfl,x,y⟩; exact ⟨_,⟨rfl,x⟩,rfl,y⟩

structure Plan where
  proc : Proc
  initial : Pair
  left : List String
  right : List String

def plan (p : Proc) (ln : Line) (w : Pair) : Plan :=
  let (mid,xs) := parallelInputs p [] w.left.args ln
  let (last,ys) := parallelInputs mid w.left.args w.right.args ln
  ⟨last,w,xs,ys⟩

namespace Plan

def label (plan : Plan) (which : String) := s!"parallel {plan.proc.body.size} {which}"

def leftCall (p : Plan) (total : Bool) : Invocation :=
  ⟨p.initial.left.name,parallelCut total p.left,.branch (p.label "left yes") (p.label "left no")⟩

def rightCall (p : Plan) (total success : Bool) : Invocation :=
  let edge := if success then .branch p.initial.both p.initial.leftOnly else .branch p.initial.rightOnly p.initial.neither
  ⟨p.initial.right.name,parallelCut total p.right,edge⟩

def steps (p : Plan) (total : Bool) : List Instruction :=
  let fallback := if total then p.label "left" else p.initial.unstarted
  [.text ["parallel dispatch","->",p.label "left",fallback],
   .invoke (p.leftCall total),.invoke (p.rightCall total true),.invoke (p.rightCall total false)]

def routes (p : Plan) (total : Bool) := (p.steps total).map Instruction.words

def labels (p : Plan) := [(p.label "left",p.proc.body.size+1),(p.label "left yes",p.proc.body.size+2),
  (p.label "left no",p.proc.body.size+3)]

def emitted (p : Plan) (rows : List Line) : Proc :=
  {p.proc with body := p.proc.body ++ rows.toArray, labels := p.labels.reverse ++ p.proc.labels}

end Plan

def Resolved (resolve : Resolve) (params : List String) (ln : Line) (x : Instruction × Nat) (line : Line) :=
  let row := {ln.forTarget (if x.2 < 2 then 0 else 1) with content := x.1}
  match x.1 with
  | .invoke call => ∃ tys, Children.Typed resolve params call.target tys ∧ line = {row with resolvedCall := some tys}
  | _ => line = row

def Produced (resolve : Resolve) (ln : Line) (p : Plan) (out : Proc) :=
  ∃ rows, Types.Each (Resolved resolve p.proc.params ln) (p.steps ln.totalFork).zipIdx rows ∧ out = p.emitted rows

end Parallel

end ViveProofs.CoreSyntax.Ebnf.StorageCall
