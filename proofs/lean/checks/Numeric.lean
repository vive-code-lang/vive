-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Expressions
import ViveProofs.Surface.Frontend

open Vive.Compiler.Correspondence

run_cmd
  -- Both calls are part of the authored tree. The certificate ties its
  -- mathematical result to the selected worker for all input words.
  let files ← Vive.Source.load "../../core/tests/integration/source_forms/packed_words.vive"
  let t ← IO.ofExcept (ViveProofs.Surface.certify files "main")
  let q ← IO.ofExcept (t.selected.graph.procedure "main")
  let .ok (some (.value source)) := fileCatalog files t.input "main" | throwError "missing expression"
  let expr ← IO.ofExcept (Expression.certify (source.concrete t.selected.named) q)
  discard <| IO.ofExcept (ViveProofs.Expressions.fromExpression expr)
