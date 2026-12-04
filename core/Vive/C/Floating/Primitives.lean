-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Worker

/-!
# Numerical primitives of a parsed C worker

A primitive records the operation and its precisions. The selector
for a square root denotes the macro family in the source or the
implementation in the linked header. The reader gathers primitives
from the floating calculations in the definition's labeled blocks.
Integer branches, integer expressions and raw bit transfers require
only the scalar C storage and integer semantics.
-/

namespace Vive.C.Floating

open IEEE (Precision)

inductive Primitive (selector : Type) where
  | ofInt (dst : Precision)
  | convert (src dst : Precision)
  | sqrt (p : Precision) (variant : selector)
  | binary (p : Precision) (op : IEEE.Binary)
  | fma (p : Precision)
  deriving Repr

def Primitive.spelling : Primitive Bool → String
  | .ofInt dst => "integer to " ++ dst.spelling
  | .convert src dst => src.spelling ++ " to " ++ dst.spelling
  | .sqrt p domain => (if domain then "VV_IEEE_DOMAIN_SQRT" else "VV_IEEE_SQRT") ++ toString p.width
  | .binary p op => p.spelling ++ " " ++ op.symbol
  | .fma p => if p = .binary32 then "fmaf" else "fma"

def Invocation.primitive (p : Precision) : Invocation p selector → Primitive selector
  | .ofInt .. => .ofInt p
  | .convert src _ => .convert src p
  | .sqrt variant _ => .sqrt p variant
  | .binary op .. => .binary p op
  | .fma .. => .fma p

def Calculation.primitive? (p : Precision) : Calculation → Option (Primitive Bool)
  | .ofInt .. => some (.ofInt p)
  | .convert src _ => some (.convert src p)
  | .sqrt variant _ => some (.sqrt p variant)
  | .binary op .. => (floatingOp? op).map (.binary p)
  | .fma .. => some (.fma p)

def Formula.primitive? : Formula → Option (Primitive Bool)
  | .bits p calculation => calculation.primitive? p
  | .integer .. => none

def Block.primitive? : Block → Option (Primitive Bool)
  | .transfer fragment => fragment.rhs.primitive?
  | .ret .. | .control .. | .call .. | .compound .. => none

def Worker.primitives (w : Worker) := w.blocks.filterMap (fun (_, b) => b.primitive?)

/-- Integer conversion has a unique rounded encoding for every input.
    Its exact mathematical operand is always a finite rational. -/
def Primitive.singleResult : Primitive selector → Bool
  | .ofInt .. => true
  | _ => false

def Worker.singleResult (w : Worker) := w.primitives.all Primitive.singleResult

end Vive.C.Floating
