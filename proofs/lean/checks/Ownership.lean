-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Coverage.File
import ViveProofs.Ownership

/-! Read the declared provider and its actual Surface clients. The
two clients differ in the precedence of refused finalizers. Their
selected instructions must distinguish that case. -/
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence

run_cmd
  let base := "../../surface/tests/resources/stack-four/"
  let provider : System.FilePath := base ++ "library.vive"
  let client ← Coverage.loadFile "../../surface/spec/examples/scoped-duty-matches.vive" (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let keep ← IO.ofExcept <| ViveProofs.Ownership.certify client.program catalog "run_keep"
  let replace ← IO.ofExcept <| ViveProofs.Ownership.certify client.program catalog "run_replace"
  if (Marked.certify replace.toSelection.source keep.proc).isOk then
    throwError "the keep worker accepted a replacing source policy"
  for name in ["run_keep", "run_replace"] do
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog name)
  -- Changing the last binding's policy can affect cleanup only after
  -- both owners have been acquired. The prefix certificate still applies.
  let source := keep.toSelection.source
  let .function fn := source.fn.decl.value | throwError "missing function"
  let .statements stmts := fn.body | throwError "missing statements"
  let .usingOwner p n e := stmts[1]! | throwError "missing second mark"
  let body := stmts.set! 1 (.usingOwner {p with text := "replace"} n e)
  let decl := {source.fn.decl with value := .function {fn with body := .statements body}}
  let mixed := {source with fn := {source.fn with decl}}
  discard <| IO.ofExcept (Marked.certify mixed keep.proc)
  if (Marked.Body.certify mixed keep.proc).isOk then throwError "the body ignored its last cleanup policy"
  let stack ← Coverage.loadFile (base ++ "program.vive") (some provider)
  let .client catalog := stack.evidence | throwError "missing provider catalog"
  for root in ["run3", "run4"] do
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody stack.program catalog root)
    let c ← IO.ofExcept <| ViveProofs.Ownership.certify stack.program catalog root
    let a :: b :: rest := c.prefix_.plan.scopes | throwError "missing acquisition pair"
    -- The provider returns an intermediate scalar beside its owner.
    -- Check sensitivity to an erroneous selection of that slot.
    let wrong := {c.prefix_.plan with scopes := {a with output := 1} :: b :: rest}
    if (Marked.validate c.proc wrong.protocol).isOk then
      throwError "{root} accepted the wrong slot as the first acquired owner"

  -- The same two owners are live while a helper produces a record. Its
  -- field order determines the arithmetic and the primary error.
  let path := "../../surface/tests/resources/compound-failure-scopes/record-control.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let cert ← IO.ofExcept <| ViveProofs.Ownership.certifyBody client.program catalog "run_replace"
  let source := cert.toSelection.source
  let some fields := source.types.records["Pair"]? | throwError "missing pair"
  let types := {source.types with records := source.types.records.insert "Pair" fields.reverse}
  if (Marked.Body.certify {source with types} cert.proc).isOk then
    throwError "the body accepted a reversed record projection"

  -- Explicit generic vector providers are specialized by the linker.
  let path := "../../surface/tests/records/field-scopes/source.vive"
  let client ← Coverage.loadFile path (some "../../core/std/owned_vector.vive")
  let .client catalog := client.evidence | throwError "missing provider catalog"
  for root in ["keep", "replace"] do
    discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog root)

  let path := "../../surface/tests/resources/count-compound-scopes/named-candidate.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  discard <| IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog "run_replace")

  -- This historical rejection now admits an iteration-local owner.
  -- Its acquisition and release repeat for each index in the argument.
  let path := "../../surface/tests/resources/count-four/scopes/negative/marked-acquisition-inside-count.vive"
  let client ← Coverage.loadFile path (some provider)
  let .client catalog := client.evidence | throwError "missing provider catalog"
  let c ← IO.ofExcept (ViveProofs.Ownership.certifyBody client.program catalog "probe")
  let source := c.toSelection.source
  let .function fn := source.fn.decl.value | throwError "missing function"
  let .statements stmts := fn.body | throwError "missing statements"
  let .count i endpoint body := stmts[1]! | throwError "missing counted loop"
  let stmts := stmts.set! 1 (.count i (.literal endpoint.site 0) body)
  let decl := {source.fn.decl with value := .function {fn with body := .statements stmts}}
  if (Marked.Body.certify {source with fn := {source.fn with decl}} c.proc).isOk then
    throwError "a zero-trip loop authorized the original iteration-local acquisitions"

