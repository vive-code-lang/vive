-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess

namespace Vive.Core.Loops.Ordered

structure Invocation where
  pc : Nat
  op : Op
  sample : Nat
  captureHome : Option Nat
  success : Nat
  refusal : Nat
  deriving Inhabited

/-- An ordered operation on complete input and output elements. The call and
    its ordinary and exceptional exits belong to the original checked site. -/
structure Elements where
  input : ByteLayout
  output : ByteLayout
  source : Nat
  destination : Nat
  read : Nat
  written : Nat
  length : Nat
  finish : Nat
  invocation : Invocation
  capture : Option (MapCapture × Nat)
  overflow : Option Nat
  identity : Bool := false
  zeroIdentity : Bool := false
  selectedByte : Bool := false
  valueFit : Bool := false
  captureFit : Bool := false
  deriving Inhabited

def Elements.wordCapture? (m : Elements) : Option Nat :=
  match m.capture with
  | some (.word,i) => some i
  | _ => none

def Elements.boundedCapture? (m : Elements) : Option Nat :=
  if !m.valueFit && m.captureFit && m.overflow.isSome && m.output.bytes < 8 then
    m.wordCapture? else none

def Elements.byteShift? (m : Elements) : Option Nat :=
  if m.selectedByte && m.output == .u8 then m.wordCapture? else none

structure IdentityArm where
  zeroCapture? : Option Nat
  checkSeparation : Bool

/-- A mapper can preserve the word even when the transfer changes its width.
    Only an equal-width transfer can bypass the mapper in the identity arm. -/
def Elements.identityArm? (m : Elements) (proc : Proc) (admitted : Bool) : Option IdentityArm := do
  guard (m.input.bytes == m.output.bytes && (m.identity || m.zeroIdentity))
  let zeroCapture? := if m.identity then none else m.wordCapture?
  let checkSeparation := m.source != m.destination && !(admitted && ByteRanges.separateArgs proc m.source m.destination)
  return {zeroCapture?, checkSeparation}

end Vive.Core.Loops.Ordered
