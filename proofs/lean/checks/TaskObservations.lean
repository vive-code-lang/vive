-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Correspondence.Framed.Certificate
import Vive.Compiler.Correspondence.Framed.TaskDuty.Report
import Vive.Compiler.Correspondence.Reader
import Vive.Core.KeyLower
import Vive.Source.Module

open Vive Vive.Compiler.Correspondence

run_cmd
  for (name,count) in [("source",3),("partition",3),("readers",4),("inputs",3),("nested",2),("records",1),("quoted",1)] do
    let file := FileSource.of (← Source.load s!"../../surface/tests/concurrency/scopes/{name}.vive")
    let input ← IO.ofExcept file.check
    let reader := report (some file) input
    let (graph,named) ← IO.ofExcept (input.prepareRoots "run")
    let v ← IO.ofExcept (Selection.validate reader.src input graph named "run")
    let cert ← IO.ofExcept (Whole.certify reader.catalog v)
    discard <| IO.ofExcept (Framed.certify cert)
    let table ← IO.ofExcept (Framed.TaskDuty.inventory cert)
    unless (table.val.map (·.bindings.length)).sum == count do throwError "missing scoped observation"

/- The parent drops one ticket and overwrites saved. The dispatcher
   overwrites due. Only bonus survives both transfers. -/
run_cmd
  let text := "record Ticket
fn pay(n:word) -> a b c:word
  return n,n,n
fn split(n:word) -> a b c:word
  invoke pay(n,a,b,c)?
  c = 6
  return a,b,c
pub fn run(n:word):word
  let a b skipped:Ticket
  invoke split(n,saved,bonus,due)?
  pack a
  pack b
  if false
    pack skipped
    unpack skipped
  if n == 0
    unpack a
  else
    drop a
    saved = 5
  unpack b
  return saved +% bonus +% due"
  let graph ← IO.ofExcept (Compiler.fromFiles {texts := [("manual.vive",text)]})
  let q ← IO.ofExcept (graph.procedure "run")
  let verify := Framed.TaskDuty.certify (fun p => p.name == "split")
  for (ticket,results,valid) in [("skipped",[],true),("a",[],false),("b",["saved"],false),
                                  ("b",["due"],false),("b",["bonus"],true)] do
    let some row := Framed.TaskDuty.place q q ⟨ticket,results⟩ | throwError "missing ticket or payload"
    unless (verify row graph q).isOk == valid do
      throwError "unexpected observation for {ticket} with {results}"
    let swapped := row.sender.map fun (_,args) => ("pay",args)
    if ticket == "b" && (verify {row with sender := swapped} graph q).isOk then
      throwError "accepted a ticket without a matching dispatcher reply"
  let changed := text.replace "  invoke pay(n,a,b,c)?" "  edited := n +% 1\n  invoke pay(edited,a,b,c)?"
  let g ← IO.ofExcept (Compiler.fromFiles {texts := [("edited.vive",changed)]})
  let proc ← IO.ofExcept (g.procedure "run")
  let some b := Framed.TaskDuty.place proc proc ⟨"b",["bonus"]⟩ | throwError "missing edited ticket"
  if (verify b g proc).isOk then throwError "accepted a changed input as an unchanged capture"
