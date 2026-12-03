-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Query
import ViveProofs.Arithmetic.Conversion.Library

/-!
# The numerical result of the selected IEEE order library

Each captured root reads two word carriers and writes one word.
The symbolic reader resolves its private key calls in the actual
selected graph. `comparison_law` identifies the result with the
exact numerical relation or extremum on the extracted inputs.
`comparison_result` gives the successful, memory-preserving
Reference execution on every pair of words.
-/

namespace ViveProofs.Arithmetic.Order

open Vive.IEEE (Precision)
open Conversion (File PairLaw Delivered pair)

abbrev comparison := Vive.Compiler.Correspondence.Conversion.Order.schema

theorem comparison_law (p : Precision) (op : Operation) : PairLaw (comparison p op) (output p op) := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨x,y⟩
  refine ⟨_, rfl, ?_⟩
  apply formula_eval op (Floating.unpack_valid ..) (Floating.unpack_valid ..)
    (source_eval p (.input 0)) (source_eval p (.input 1))

theorem comparison_result (cert : File files name (comparison p op)) (x y : UInt64) :
    Delivered cert.translation.selected.graph cert.proc policy mem (extra+cert.spec.program.fuel)
      (pair (x,y)) (output p op x y) :=
  cert.delivers (comparison_law p op) (x,y)

end ViveProofs.Arithmetic.Order
