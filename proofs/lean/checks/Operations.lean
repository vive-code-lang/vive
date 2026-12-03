-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Coverage.File
import ViveProofs.Ownership

/-! Private operation claims on real retained declarations. -/
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

run_cmd do
  let dir := "../../surface/tests/operations/"
  let provider := "../../core/bench/resource/owned-read/protocol.vive"
  for path in ["retire/candidate","retire/candidate-trap"] do
    let f ← Coverage.loadFile (dir ++ path ++ ".vive") (some provider)
    let .client catalog := f.evidence | throwError "missing duty catalog"
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody f.program catalog "retire")

  for (path,root) in [("whole_read/staged/target","surface_finish_target"),
      ("composition/continuation-candidate","surface_finish"),
      ("settlement/nested/source/row/inferred","surface_finish"),
      ("settlement/nested/source/integration/named-permuted","surface_finish")] do
    let f ← Coverage.loadFile (dir ++ path ++ ".vive") (some provider)
    let .client catalog := f.evidence | throwError "missing private operation catalog"
    let proof ← IO.ofExcept (ViveProofs.Ownership.Operations.certify f.program catalog root)
    discard <| IO.ofExcept proof.equivalence
    unless proof.stored.meaning.retains do throwError "lost original root value in provider continuation"
    -- Read the retained declaration without any generated command lines.
    let original := {proof.stored.origin with lines := #[]}
    let c := Operation.client original proof.stored.source.resolve proof.named
    discard <| IO.ofExcept (Operation.certify c proof.graph proof.worker)
    if path == "whole_read/staged/target" then
      let some (token,v) := c.authored.literals[0]? | throwError "missing hidden literal"
      let wrong := {c with authored := {c.authored with literals := #[(token,v+1)]}}
      if (Operation.certify wrong proof.graph proof.worker).isOk then
        throwError "accepted changed initial word"
      let initial ← IO.ofExcept (Operation.first c proof.graph)
      let callee := initial.callee.proc
      let bad := callee.withCode #[.step (.drop initial.root) 1 1,.ret true]
      let badGraph := {proof.graph with procs := proof.graph.procs.map (fun p => if p.decl.name == callee.decl.name then bad else p)}
      let cert ← IO.ofExcept (Operation.certify c badGraph proof.worker)
      if cert.retains then throwError "accepted loss of original root in provider"
    if path == "composition/continuation-candidate" then
      let mut checked := false
      for (instr,pc) in proof.worker.code.zipIdx do
        let .step (.exchange buf (.lit i) x) y n := instr | continue
        let code := proof.worker.code.set! pc (.step (.exchange buf (.lit (i+1)) x) y n)
        if (Operation.certify c proof.graph (proof.worker.withCode code)).isOk then
          throwError "accepted changed buffer position"
        let graph := {proof.graph with procs := proof.graph.procs.map fun q => if q.decl.name == root then q.withCode code else q}
        let before := Operation.Execution.program catalog proof.named proof.graph
        if (Lexical.Owned.Exact.verify before graph).isOk then
          throwError "accepted changed exchange index in the operational model"
        checked := true
      unless checked do throwError "missing buffer exchange in the continuation"

  -- The foreign ack receives the job handle, while local helpers retain the view.
  let foreign := "../../core/bench/foreign/owned-buffer/read.vive"
  let f ← Coverage.loadFile (dir ++ "whole_read/staged/ack.vive") (some foreign)
  let .client catalog := f.evidence | throwError "missing foreign operation catalog"
  let ack ← IO.ofExcept (ViveProofs.Ownership.Operations.certify f.program catalog "surface_finish_ack")
  discard <| IO.ofExcept ack.equivalence
  unless ack.stored.meaning.retains do throwError "lost root across foreign ack"

  -- Replay the documented lexical-provider recipe, including handlers.
  IO.FS.withTempDir fun tmp => do
    let file := tmp / "provider.vive"
    let text ← IO.FS.readFile provider
    let handlers ← IO.FS.readFile "../../core/bench/resource/read-continuations/fixture.vive.in"
    IO.FS.writeFile file (text ++ handlers)
    for name in ["selector","explicit-exits"] do
      let f ← Coverage.loadFile (dir ++ "whole_read/lexical/source/" ++ name ++ ".vive") (some file.toString)
      let .client catalog := f.evidence | throwError "missing lexical catalog"
      let proof ← IO.ofExcept (ViveProofs.Ownership.Operations.certify f.program catalog "surface_finish")
      discard <| IO.ofExcept proof.equivalence
      unless proof.stored.meaning.retains do throwError "lost original root during a lexical handler"
      if name != "selector" then continue
      let c := Operation.client proof.stored.origin proof.stored.source.resolve proof.named
      let some role := c.authored.extra[0]? | throwError "missing anchored header role"
      let extra := c.authored.extra.set! 0 {role with anchor := {role.anchor with text := "other"}}
      if (Operation.certify {c with authored := {c.authored with extra}} proof.graph proof.worker).isOk then
        throwError "accepted incoming duty on a different root"
