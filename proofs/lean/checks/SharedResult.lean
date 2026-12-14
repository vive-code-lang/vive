-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.SharedResult
import ViveProofs.Surface.Frontend
import Lean

open ViveProofs.Surface.SharedResult

private def checkField (ty input selection : String) : Lean.Elab.Command.CommandElabM Unit := do
  let text := s!"record Row payload:u8[8]
pub fn choose(head:{input}, rows:&slots<buffer<u8>>, use i n:word):{ty}@head|rows
  if use != 0
    whole:{ty} := {selection}
    if use == 2 return whole
    return whole[1,n]
  return rows[i][..n]"
  let files : Vive.Source.Files := {texts := [("choose.vive",text)]}
  let graph := (← IO.ofExcept (ViveProofs.Surface.certify files "choose")).selected.graph
  let q ← IO.ofExcept (graph.procedure "choose")
  let _ ← IO.ofExcept (check graph q 5)
  for root in ["head","rows"] do
    let args := q.decl.args.modify 5 fun r => {r with origins := some (.exact root ())}
    if (check graph {q with decl := {q.decl with args}} 5).isOk then
      throwError "accepted {root} as the sole input on both branches"
  let code : Array Vive.Core.Instr := q.code.map fun ins => match ins with
    | .step op@(.borrowCell ..) yes _ => .step op yes yes
    | _ => ins
  if (check graph (q.withCode code) 5).isOk then
    throwError "traced a result through a refused cell loan"

run_cmd for ty in ["bytes","view<u8>","bytes<u16le>"] do
  checkField ty "&Row" "head.payload[..]"
  checkField ty "Row[]" "head[i].payload"
  checkField ty "cell<buffer<u8>>[]" "head[i][0]"
