-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.Expected
import ViveProofs.Inference.Bodies.Occurrences.Statements.Region

/-! A while loop records its Boolean test and the
    entire nested source block in the shared chart. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

private theorem repeat_ (e_ : Term plan.allowed e) (go : Block plan env xs) (ctx : Conversions.Scripts.Entry plan q)
    (h : q.env = env) (ok : Parser.Reads (Blocks.repeatBody e xs) q y z) : Journey plan q z (cmd (.loop e xs)) := by
  obtain ⟨_,_,cond,run⟩ := (reads_bind ..).mp ok
  obtain ⟨_,_,body,pure_⟩ := (reads_bind ..).mp run
  cases pure_
  have fst := test e_ ctx.context cond
  have snd := go.nested (fst.after ctx) (fst.env.trans h) body
  exact fst.join snd fun a b => .loop a b

theorem loop (e_ : Term plan.allowed e) (go : Block plan env xs) : One plan env (.loop e xs) := by
  intro q lead y z ctx h ok
  rw [Blocks.repeat_eq] at ok
  have b := region .iteration ctx (fun read => repeat_ e_ go (ctx.push .iteration) h read) ok
  exact b.writes

end ViveProofs.Inference.Bodies.Occurrences.Statements
