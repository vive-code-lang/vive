-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Optimize.Pipeline
import Vive.Core.Optimize.TerminalWords
import ViveProofs.Optimization.WordFacts.Physical.Invocation

open Vive.Core
open ViveProofs.Optimization.WordFacts.Physical

run_cmd
  let p ← Vive.Compiler.load "../../core/bench/optimizer/constants/control.vive"
  let args := fun n => if n == "adjust" then #[some (9 : UInt64)] else #[]
  discard <| IO.ofExcept (check p "main" args)
  if (check p "main" (fun n => if n == "adjust" then #[some 10] else #[])).isOk then
    throwError "accepted a different argument at the call of adjust"

  -- A branch chooses between shifts by 64 and 65, which have different
  -- effects after the shift count is reduced modulo the machine width.
  let main ← IO.ofExcept (p.procedure "main")
  let g := main.graph
  let altered := g.parameters.map fun param => param.rename fun v =>
    if v == .literal 65 then .literal 64 else v
  let damaged := {main with graph := SSA.Graph.ofSites g.sites g.heads altered g.values g.calls g.fixedInputs}
  if (inspect (retention p .unrestricted) (SSA.WordFacts.contextOf damaged #[])).isOk then
    throwError "accepted an altered incoming shift count at the join"

  -- The nested coefficient worker transforms four different constants
  -- at four call sites. Its returns feed a later worker inside a loop.
  let p ← Vive.Compiler.load "../../core/tests/fixtures/media/planar.vive"
  let root := "planar_band"
  let (chosen,_) ← IO.ofExcept (p.reachableNamed root)
  let opt ← IO.ofExcept (Optimizer.run chosen root)
  let args := (Optimizer.wordInputs opt.graph root opt.effects {}).arguments
  discard <| IO.ofExcept (inspectProgram opt.graph root args true)
  let some rgb := opt.graph.procs.find? (·.decl.sourceName == "sws_yuv_rgb") |
    throwError "missing nested RGB worker"
  let altered := fun n => if n == rgb.decl.name then (args n).set! 5 (some 89831) else args n
  if (inspectProgram opt.graph root altered true).isOk then
    throwError "accepted a different coefficient after nested helper returns"

run_cmd
  let size := 16384
  let copies : Array SSA.Site := (Array.range size).map fun i =>
    {instruction := .step (.set (.place ⟨i % 2⟩) (.load ⟨1 - i % 2⟩)) (i + 1) (size + 1)}
  -- Clobber the original after forwarding it to the other result.
  let sites := copies ++ #[{instruction := .step (.set (.place ⟨1⟩) (.literal 42)) (size + 1) (size + 1)},
                           {instruction := .ret true}]
  let p : CheckedProc := {decl := default, graph := SSA.Graph.ofSites sites #[] #[] #[] {}}
  let summary := TerminalWords.summarize p (fun _ => [0,1])
  unless summary [0] 0 == some ⟨true,[.reg 1,.lit 42]⟩ && (summary [1] 0).isNone do
    throwError "lost an entry word while summarizing a long return path"
