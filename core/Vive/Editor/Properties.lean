-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.References
import Vive.Core.ExclusiveSlices.Children

namespace Vive.Editor

/-- Built-in properties read a word. Variant visibility and typed strides
    depend on the declarations available to the current file. -/
structure PropertyScope where
  records : List Core.Record := []
  origin : String := ""
  deriving Inhabited

def PropertyScope.names (s : PropertyScope) (ty : Core.Ty) : List String := Id.run do
  if ty.isScalar then return []
  if (Core.ExclusiveSlices.element? ty).isSome then return ["len"]
  let mut names := ["len","capacity"].filter fun n => (Core.Check.storageMeasure? ty.byteCarrier n).isSome
  if (ty.tagAccess? (Core.findDecl? s.records Core.Record.name) s.origin).isSome then
    names := names ++ ["tag"]
  if (Core.Check.viewStride? s.records ty).any (·.isOk) then
    names := names ++ ["stride"]
  return names

end Vive.Editor
