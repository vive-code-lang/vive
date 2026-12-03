-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Coverage.File
import ViveProofs.Ownership.Lexical

open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

run_cmd do
  let dir := "../../surface/tests/"
  let provider := dir ++ "resources/count-iteration/preserved/provider.vive"
  let host := dir ++ "host-fields/captures/provider.vive"
  let ordering := dir ++ "host-ordering/algorithm/provider.vive"
  for (path,lib,name) in [
      ("host-ordering/algorithm/source.vive",ordering,"run"),
      ("host-ordering/captured/candidate.vive",ordering,"run"),
      ("host-fields/captures/text-slice.vive",host,"run"),
      ("host-fields/captures/indexed/candidate.vive",host,"called"),
      ("numeric/shifts/host.vive",host,"run"),
      ("numeric/bitwise/host.vive",host,"selected"),
      ("numeric/division/host.vive",host,"run"),
      ("collections/counted/candidate.vive","../../core/std/owned_vector.vive","run"),
      ("pattern-in-scope/sources/helper/keep.vive",provider,"read_work"),
      ("pattern-scope-composition/sources/modules/entry.vive",provider,"run")] do
    let files ← Coverage.loadFile (dir ++ path) (some lib)
    let .client cat := files.evidence | throwError "missing lexical catalogue"
    let proof ← IO.ofExcept (ViveProofs.Ownership.Lexical.certify files.program cat name)
    if path == "host-fields/captures/text-slice.vive" then
      let q := proof.family.worker
      let mut tested := false
      for (instr,pc) in q.code.zipIdx do
        let .step (.host (.textEq x _)) y n := instr | continue
        let changed := q.withCode (q.code.set! pc (.step (.host (.textEq x x)) y n))
        let graph := {proof.graph with procs := proof.graph.procs.map fun w => if w.decl.name == name then changed else w}
        if (Lexical.Owned.certifyProgram cat graph proof.named name).isOk then
          throwError "accepted comparison against the same host field"
        tested := true
      unless tested do throwError "missing host text comparison"
    if !path.startsWith "pattern-scope-composition/" then continue
    -- Mutate the linked pure fallback called by a refutable binding
    -- in a helper of the owning worker. Its new literal is in-domain.
    let some target := proof.graph.procs.find? (·.decl.sourceName == "fallback") | throwError "missing linked fallback"
    let mut tested := false
    for (instr,pc) in target.code.zipIdx do
      let .step (.set dst (.lit 0)) y n := instr | continue
      let changed := target.withCode (target.code.set! pc (.step (.set dst (.lit 17)) y n))
      let procs := proof.graph.procs.map fun q => if q.decl.name == target.decl.name then changed else q
      let graph := {proof.graph with procs}
      unless (Typing.certify graph name).isOk do throwError "expected a well-typed alternate body"
      if (Lexical.Owned.certifyProgram cat graph proof.named name).isOk then
        throwError "accepted changed literal in a recursively interpreted helper"
      tested := true
    unless tested do throwError "missing original literal"

  -- The converse reconstructs each request from public operands.
  let outcomes := dir ++ "resources/finalizer-owned-results/provider.vive"
  for (path,lib,name) in [
      ("numeric/shifts/host.vive",host,"run"),
      ("inference/private-resource-view-results/candidate/application.vive","../../core/std/vector_transfer.vive","is_empty"),
      ("resources/finalizer-owned-results/copyable-nonzero-payload.vive",outcomes,"run")] do
    let files ← Coverage.loadFile (dir ++ path) (some lib)
    let .client cat := files.evidence | throwError "missing lexical catalogue"
    let local_ ← IO.ofExcept (ViveProofs.Ownership.Lexical.certify files.program cat name)
    let verified ← IO.ofExcept local_.equivalence
    let wrong := {verified.source with contracts := fun n =>
      let before := verified.source.contracts n
      if n == name then {before with width := before.width + 1} else before}
    if (Lexical.Owned.Exact.verify wrong local_.graph).isOk then
      throwError "accepted an extra public result lane"
