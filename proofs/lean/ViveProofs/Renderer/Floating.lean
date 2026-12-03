-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Emission

/-!
# VC-007 · IEEE instructions in emitted C

`Vive.Core.Native.FloatingC.inspect?` reads the actual text from the
scalar instruction emitter and validates the operands, operations,
destination and labels. `emitted_step` proves that its execution in
the C model realizes a permitted Core successor for any `IEEEPlatform`.
The input slots must have corresponding C objects and the destination
must be writable and distinct from other homes. The target assumption
covers numerical results of strict floating operations. The analysis
observes the raw result bits and the store.
-/
