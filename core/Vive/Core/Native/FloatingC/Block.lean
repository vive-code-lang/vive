-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Parser
import Vive.Core.Native.ScalarC.Checked

/-!
# Translation validation for emitted IEEE statements

The validator compares the parsed C operators, precision, physical
operand places, destination and both control labels with the selected
Core instruction. It accepts either square-root macro of the required
width. Its checked binary32 import requires the high-bit refusal
branch before assignment. All arithmetic expressions contain one
primitive operation between the input and result bitcasts.
-/

namespace Vive.Core.Native.FloatingC

open ScalarC (Homes)
open C.Scalar (Expr Place)
open C.Floating (Fragment Formula)

def load (h : Homes) (i : Nat) : Option Expr := (h.place i).map (fun place => .load (.outer place))

/-- The destination cast reads the declared carrier, including signed slots. -/
def integerArg (h : Homes) : Arg → Option Expr
  | .lit w => some (.literal .u64 w.toNat)
  | .reg i => load h i

def operator : IEEE.Binary → C.Scalar.Binary
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

def signMask (p : IEEE.Precision) : Expr := .literal .u64 (2 ^ (p.width - 1))

def overflow (x : Expr) : Expr :=
  .unary .logicalNot (.binary .le x (.cast C.Floating.uint32 (.literal .i64 4294967295)))

def resultType : ScalarInstr → Option C.Scalar.CType
  | .bits .. => some .u64
  | .fromBits p _ | .ofInt p .. | .convert _ p _ | .neg p _
  | .sqrt p _ | .binary p .. | .fma p .. => some (C.Floating.carrier p)
  | _ => none

def domainRoot : Formula → Bool
  | .bits _ (.sqrt domain _) => domain
  | _ => false

def rhs (h : Homes) (domain : Bool) : ScalarInstr → Option Formula
  | .fromBits _ x => do return .integer (← h.arg x)
  | .bits _ i => do return .integer (← load h i)
  | .neg p i => do return .integer (.binary .xor (← load h i) (signMask p))
  | .ofInt p rep x => do return .bits p (.ofInt (.cast (.fixed rep) (← integerArg h x)))
  | .convert p q i => do return .bits q (.convert p (← load h i))
  | .sqrt p i => do return .bits p (.sqrt domain (← load h i))
  | .binary p op i j => do return .bits p (.binary (operator op) (← load h i) (← load h j))
  | .fma p i j k => do return .bits p (.fma (← load h i) (← load h j) (← load h k))
  | _ => none

def branch (h : Homes) (no : String) : ScalarInstr → Option (Expr × String)
  | op@(.fromBits .binary32 x) =>
    if ScalarInstr.canTakeFailure op then (h.arg x).map fun e => (overflow e, no) else none
  | _ => none

abbrev Match (h : Homes) (dst : Nat) (op : ScalarInstr) (yes no : String) (f : Fragment) :=
  h.place dst = some f.dst ∧ rhs h (domainRoot f.rhs) op = some f.rhs ∧
    branch h no op = f.branch ∧ f.next = yes

structure Certificate (h : Homes) (dst : Nat) (op : ScalarInstr) (yes no text : String) where
  block : Fragment
  parsed : C.Floating.Parser.parseFragment text = some block
  valid : Match h dst op yes no block

def certify? (h : Homes) (dst : Nat) (op : ScalarInstr) (yes no text : String) :
    Option (Certificate h dst op yes no text) := do
  let ⟨block, parsed⟩ ← (C.Floating.Parser.parseFragment text).attach
  if valid : Match h dst op yes no block then some ⟨block, parsed, valid⟩ else none

end Vive.Core.Native.FloatingC
