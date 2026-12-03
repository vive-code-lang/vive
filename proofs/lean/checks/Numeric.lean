-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Expressions.Reader

open ViveProofs.Expressions

run_cmd
  let files ← Vive.Source.load "../../core/tests/integration/source_forms/packed_words.vive"
  discard <| IO.ofExcept (WordProcedure.certifyFile files "main")
