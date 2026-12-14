-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Index

namespace Vive.Source.Headers

structure Products where
  shapes : Surface.Frame.RecordShapes := {}
  calls : Surface.Frame.Callables := {}

/-- A field selector reads labels directly. Instantiating a generic alias
    can also need the definitions and layouts of the preceding declarations. -/
structure ProductIndex where
  shapes : Surface.Frame.RecordShapes := {}
  headers : Thunk Products := .pure {shapes}
  name? : String → Option String := shapes.captured.lookup?

end Vive.Source.Headers
