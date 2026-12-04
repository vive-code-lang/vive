-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Collection
import Vive.Core.Reference.Library.UTF8.Encoding.Space

/-! Scalar construction, scalar readback, shortest UTF-8 encoding
    and the inclusive Unicode whitespace predicate. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Unicode
open Reference.Library.UTF8.Encoding
private def make (c : Reference.Library.Collection.Contract) (name result : String) (err := "total") :=
  rule ("UTF8.Encoding.Plan."++name) "a scalar value or a word for checked conversion" result err
    "retains the supplied word or scalar and memory" "constant" c.spec c.certify?
def cast := make Plan.cast "cast" "wraps a Unicode scalar" "rejects U+D800–DFFF and values above U+10FFFF"
def value := make Plan.value_ "value_" "returns the original word"
def encode := make Plan.encode "encode" "returns the shortest UTF-8 encoding and width, left aligned and padded with zeros"
def space := make Plan.whitespace "whitespace" "recognizes the Unicode whitespace set"
def registry : Registry
  | "utf8_scalar_from_word",[] => some cast
  | "utf8_scalar_value",[] => some value
  | "utf8_scalar_encode",[] => some encode
  | "utf8_scalar_is_whitespace",[] => some space
  | _,_ => none
end Catalog.Unicode

end ViveProofs.Libraries.Authored
