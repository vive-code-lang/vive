-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.UTF8.Views.Construct
import Vive.Core.Reference.Library.ByteCopy.Zero
import Vive.Compiler.Correspondence.Equality

/-! Byte-buffer and byte-vector construction preserves the supplied
    sequence and records the complete allocation outcome. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.ByteConstruction
open Reference.Library
private def frame := "retains the source and original regions, including the exact request outcome in the allocation ledger"
private def bytes := "a byte view with representable length"
private def no := "allocation refusal retains the input and leaves the destination vacant"
def zero := rule "ByteCopy.spec .zero" "a word length" "allocates a buffer of the requested number of zero octets"
  no frame "byte count" (ByteCopy.spec .zero) ByteCopy.Zero.read?
def copy := rule "ByteCopy.spec .buffer" bytes "initializes the buffer with every byte of the view in order"
  no frame "byte count" (ByteCopy.spec .buffer) (ByteCopy.Plain.read? false)
def vector := rule "ByteCopy.spec .vector" bytes
  "copies the view into a vector with exact logical capacity and backing rounded to the next multiple of eight"
  "an unrepresentable capacity or refused allocation leaves the destination vacant"
  frame "byte count" (ByteCopy.spec .vector) ByteCopy.Vector.read?
def text := rule "UTF8.Views.Owned.spec" "a backed or empty byte view with representable length"
  "creates the owned string with the exact validated UTF-8 bytes and aligned allocation"
  "invalid UTF-8, an unrepresentable capacity or denied allocation. Validation failure makes zero requests"
  frame "byte count" UTF8.Views.Owned.spec UTF8.Views.Owned.read?
def registry : Registry
  | "byte_buffer_zeroed",[] => some zero
  | "byte_buffer_copy",[] => some copy
  | "byte_vector_from_bytes",[] => some vector
  | "utf8_string_from_bytes",[] => some text
  | _,_ => none
end Catalog.ByteConstruction

end ViveProofs.Libraries.Authored
