-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Renderer.Floating.Worker
import ViveProofs.Expressions.Reader

open ViveProofs.Expressions

run_cmd
  let files ← Vive.Source.load "../../core/tests/integration/source_forms/packed_words.vive"
  discard <| IO.ofExcept (WordProcedure.certifyFile files "main")

run_cmd
  let mut count := 0
  let mut actions := 0
  for (path, roots) in [
      ("core/bench/declarations/finite-float.vive", ["biquad_mix@f32", "biquad_mix@f64"]),
      ("core/bench/ieee/sqrt.vive", ["root32", "root64"]),
      ("core/bench/scalar-inputs/inputs.vive", ["twice", "read_bits"]),
      ("core/design/ieee/consumers/number.vive", ["number_positive", "number_float"]),
      ("core/design/ieee/consumers/resample.vive", ["swr_neon_sum4"]),
      ("core/spec/examples/sqrt-owning.vive", ["root"]),
      ("core/spec/examples/sqrt-zero.vive", ["main"])] do
    let files ← Vive.Source.load ("../../" ++ path)
    for name in roots do
      let cert ← IO.ofExcept (ViveProofs.Renderer.Floating.certifyFile files name)
      count := count + 1
      actions := actions + cert.issued.image.source.actions.length
  IO.println s!"Certified Reference and rendered C for {count} workers containing {actions} floating-point instructions."
