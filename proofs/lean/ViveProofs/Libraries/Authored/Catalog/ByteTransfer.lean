-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.ByteCopy.Methods
import Vive.Core.Reference.Library.ByteCopy.Window.Reader
import Vive.Compiler.Correspondence.Equality

namespace ViveProofs.Libraries.Authored.Catalog.ByteTransfer
open Vive.Core.Reference.Library.ByteCopy

private def views := "two backed, separated views of word-sized lengths, with an externally writable destination"
private def held := "retains the inputs and all memory outside the copied range"

def copy (bulk : Bool) := rule "ByteCopy.Transfer.Request.spec" views
  "copies the source bytes in order to the destination prefix and returns their count"
  "a short destination leaves memory unchanged and the count vacant"
  held "bytes copied" Transfer.Request.spec (if bulk then Transfer.Bulk.bulk? else Transfer.copy?)

def window := rule "ByteCopy.Window.Request.spec" (views ++ ", two byte offsets and a count")
  "copies the source window into the destination window"
  "a mathematical endpoint beyond either view leaves memory unchanged"
  held "bytes copied" Window.Request.spec Window.range?

def registry : Registry
  | "byte_copy",[] => some (copy false)
  | "byte_copy_bulk",[] => some (copy true)
  | "byte_copy_range",[] => some window
  | name,types => Rule.countedRegistry Vive.Core.Reference.Library.ByteCopy.Methods.registry name types

end ViveProofs.Libraries.Authored.Catalog.ByteTransfer
