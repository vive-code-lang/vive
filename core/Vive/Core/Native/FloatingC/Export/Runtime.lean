-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Export
import Vive.C.Floating.Control.Read

/-!
# Linking a mixed public export with the arithmetic and control headers

The selected profile describes both compiler features and the target
register architecture. Header selection supplies the numerical
helpers from ieee.h and the admission gate from its actual include
of ieee_control.h. A worker and its wrapper share this profile and
the precise source of both runtime headers.
-/

namespace Vive.Core.Native.FloatingC.Export

open C.Floating.Header (Profile)

structure Headers (profile : Profile) (ieee envText : String) where
  arithmetic : C.Floating.Header.Certificate profile ieee
  gate : C.Floating.Control.Certificate profile ieee envText

def headers? (profile : Profile) (ieee envText : String) : Option (Headers profile ieee envText) := do
  let arithmetic ← C.Floating.Header.inspect? profile ieee
  let gate ← C.Floating.Control.inspect? profile ieee envText
  return ⟨arithmetic, gate⟩

structure Runtime (c : Public p root product) (profile : Profile) (ieee envText : String) where
  arithmetic : Binding c profile ieee
  gate : C.Floating.Control.Certificate profile ieee envText

def Public.withRuntime? (c : Public p root product) (h : Headers profile ieee envText) : Option (Runtime c profile ieee envText) := do
  let math ← c.withHeader? h.arithmetic
  return ⟨math, h.gate⟩

end Vive.Core.Native.FloatingC.Export
