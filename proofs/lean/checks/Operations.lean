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
    -- Read the retained declaration without any generated command lines.
    let original := {proof.stored.origin with lines := #[]}
    let c := Operation.client original proof.stored.source.resolve proof.named
    discard <| IO.ofExcept (Operation.certify c proof.graph proof.worker)
    if path == "whole_read/staged/target" then
      let some (token,v) := c.authored.literals[0]? | throwError "missing hidden literal"
      let wrong := {c with authored := {c.authored with literals := #[(token,v+1)]}}
      if (Operation.certify wrong proof.graph proof.worker).isOk then
        throwError "accepted changed initial word"
    if path == "composition/continuation-candidate" then
      let mut checked := false
      for (instr,pc) in proof.worker.code.zipIdx do
        let .step (.exchange buf (.lit i) x) y n := instr | continue
        let code := proof.worker.code.set! pc (.step (.exchange buf (.lit (i+1)) x) y n)
        if (Operation.certify c proof.graph (proof.worker.withCode code)).isOk then
          throwError "accepted changed buffer position"
        checked := true
      unless checked do throwError "missing buffer exchange in the continuation"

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
      if name != "selector" then continue
      let c := Operation.client proof.stored.origin proof.stored.source.resolve proof.named
      let some role := c.authored.extra[0]? | throwError "missing anchored header role"
      let extra := c.authored.extra.set! 0 {role with anchor := {role.anchor with text := "other"}}
      if (Operation.certify {c with authored := {c.authored with extra}} proof.graph proof.worker).isOk then
        throwError "accepted incoming duty on a different root"
