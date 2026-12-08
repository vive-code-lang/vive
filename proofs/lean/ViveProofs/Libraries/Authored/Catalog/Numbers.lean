-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Finite.Reader
import ViveProofs.Libraries.Authored.Numbers.Unsigned
import ViveProofs.Arithmetic.BFloat16.Result
import ViveProofs.Arithmetic.Binary16.WidenResult
import ViveProofs.Arithmetic.Binary16.NarrowResult
import ViveProofs.Arithmetic.Order.Result

/-! Bind the numerical conversion and IEEE ordering laws to
    the selected public worker, retaining its full argument
    frame on success and on conversion refusal. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Numbers
open Vive.IEEE (Precision)
open Vive.Compiler.Correspondence.Conversion (Schema)
open Vive.Compiler.Correspondence.Conversion.Binary16 (Policy)
open Vive.Compiler.Correspondence.Conversion.Order (Operation)
open Arithmetic.Conversion (WordLaw)
open ViveProofs.Libraries.Authored.Numbers
private def frame := "preserves every input encoding and memory, filling the result slot on success"
private def total := "total"
private def timed := "constant"
private def raw := "an arbitrary word carrying the source encoding in its low bits"
private def widening := "exact widening with original sign and selected NaN policy"
private def narrowing := "round to nearest, ties to even, with selected NaN policy"
private def scalar {schema : Schema} (name behavior : String) (law : WordLaw schema f) :=
  rule name raw behavior total frame timed (one (result f)) (one? law)
def bfWide (canonical) := scalar "Arithmetic.BFloat16.wideWord" widening (Arithmetic.BFloat16.widen_law canonical)
def bfWideFlush := scalar "Arithmetic.BFloat16.wideFlushWord"
  "widening with signed zero for subnormals and canonical quiet NaN for either sign of NaN"
  Arithmetic.BFloat16.widen_flush_law
def bfNarrow := scalar "Arithmetic.BFloat16.narrowWord" narrowing Arithmetic.BFloat16.narrow_law
def bfFlush := scalar "Arithmetic.BFloat16.flushWord"
  "round to nearest, ties to even, mapping subnormal inputs to signed zero and NaNs to canonical quiet NaN"
  Arithmetic.BFloat16.flush_law
def wide (mode) := scalar "Arithmetic.Binary16.wideWord" widening (Arithmetic.Binary16.widen_law mode)
def narrow (p raw) := scalar "Arithmetic.Binary16.narrowWord" narrowing (Arithmetic.Binary16.narrow_law p raw)
def compare_ (prec : Precision) (m : Operation) := rule "Arithmetic.Order.output" "two arbitrary words carrying IEEE encodings"
  (match m with
  | .eq | .lt | .le => "returns the comparison bit, unordered for NaNs and equal for signed zeros"
  | .min | .max => "returns the number extremum with signed-zero ordering and canonical quiet NaN if both are NaNs")
  total frame timed (two (both (Arithmetic.Order.output prec m))) (two? (Arithmetic.Order.comparison_law prec m))
def signed := rule "Arithmetic.Floating.signedConvert" "a signed two's-complement 64-bit word"
  "nearest-even binary64 value of the signed integer" total frame timed
  (one (signedResult .binary64)) (unary? (signedLaw .binary64))
def unsigned (up) := rule "Arithmetic.Conversion.unsignedResult" "an arbitrary binary64 encoding"
  (if up then "ceiling rounded to an unsigned integer" else "truncation rounded to an unsigned integer")
  "nonfinite values and values ≤ -1 or ≥ 2^64 leave the output vacant" frame timed
  (Unsigned.spec up) (Unsigned.read? up)
private def windows := "two disjoint, representable byte windows with backed destination"
private def preserves := "preserves both descriptors and all bytes outside the destination"
def row (alias_ : Bool) (f : Rows.Format) := rule "Numbers.Rows.Windows.output_map" windows
  "maps the numerical conversion over every original little-endian field"
  "partial fields or unequal element counts preserve the complete initial memory"
  preserves "number of fields"
  (Rows.spec f) (if alias_ then Rows.Alias.read? f else Rows.read? f)
def finiteRow (alias_ : Bool) := rule "Numbers.Rows.Finite.output_map" windows
  "stores nearest-even bfloat16 values when every binary32 input and its rounded result are finite"
  "partial fields or unequal counts preserve memory. Numerical refusal writes every raw rounded field"
  preserves "number of binary32 fields" Rows.Finite.spec
  (if alias_ then Rows.Alias.forward? Rows.Finite.read? else Rows.Finite.read?)
private def order (p : Precision) : String → Option Rule
  | "compare_key" => some (rule "Arithmetic.Order.comparisonKey" "raw encoding, NaN sentinel and zero policy"
      "NaNs return the supplied sentinel. Signed zeros share a key unless a nonzero policy ranks -0 just below +0"
      total frame timed (numeric Arithmetic.Order.keyInputs (result (Arithmetic.Order.comparisonKey p)))
      (numeric? (Arithmetic.Order.compareKey_law p)))
  | "sort_key" => some (scalar "Arithmetic.Order.rank"
      "distinct unsigned rank for each encoding, including signed zeros and NaN payloads" (Arithmetic.Order.rank_law p))
  | "from_sort_key" => some (scalar "Arithmetic.Order.unrank"
      "recovers the exact encoding from a rank at the selected width" (Arithmetic.Order.unrank_law p))
  | "eq" => some (compare_ p .eq) | "lt" => some (compare_ p .lt) | "le" => some (compare_ p .le)
  | "min_number" => some (compare_ p .min) | "max_number" => some (compare_ p .max)
  | "to_raw_f16_bits" => some (narrow p true) | "to_f16_bits" => some (narrow p false)
  | _ => none
def method : String → Option Rule
  | "widen_bits_row" => some (row true (.widen false))
  | "widen_canonical_row" => some (row true (.widen true))
  | "widen_flush_row" => some (row true .widenFlush)
  | "narrow_row" => some (row true .narrow)
  | "narrow_flush_row" => some (row true .flush)
  | "narrow_finite_row" => some (finiteRow true)
  | "bf16_to_f32_row" => some (row false (.widen false))
  | "bf16_to_canonical_f32_row" => some (row false (.widen true))
  | "bf16_to_f32_flush_row" => some (row false .widenFlush)
  | "f32_to_bf16_row" => some (row false .narrow)
  | "f32_to_bf16_flush_row" => some (row false .flush)
  | "f32_to_finite_bf16_row" => some (finiteRow false)
  | "i64_to_f64" => some signed
  | "f64_ceil_u64" => some (unsigned true)
  | "f64_trunc_u64" => some (unsigned false)
  | "bf16_bits_to_f32_bits" | "widen_bits" => some (bfWide false)
  | "bf16_bits_to_canonical_f32_bits" | "widen_canonical" => some (bfWide true)
  | "bf16_bits_to_f32_flush_bits" | "widen_flush" => some bfWideFlush
  | "f32_bits_to_bf16_bits" | "narrow" => some bfNarrow
  | "f32_bits_to_signed_nan_bf16_bits" => some (scalar "Arithmetic.BFloat16.signedWord"
      "round to nearest, ties to even, retaining the sign of a canonicalized NaN" Arithmetic.BFloat16.signed_law)
  | "f32_bits_to_bf16_flush_bits" | "narrow_flush" => some bfFlush
  | "f16_bits_to_f32_bits" => some (wide .raw)
  | "f16_bits_to_quiet_f32_bits" => some (wide .quiet)
  | "f16_bits_to_canonical_f32_bits" => some (wide .canonical)
  | n =>
    let part := n.drop 9
    if n.startsWith "f32_bits_" then order .binary32 part
    else if n.startsWith "f64_bits_" then order .binary64 part
    else none
def registry : Registry | n,[] => method n | _,_ => none
end Catalog.Numbers

end ViveProofs.Libraries.Authored
