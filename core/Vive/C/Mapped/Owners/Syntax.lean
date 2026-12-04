-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Setup
import Vive.C.Mapped.Vectors.Syntax

/-! Calls and accesses on the private owner of a mapped C worker.
An optional failure target denotes an explicit index test. -/
namespace Vive.C.Mapped.Owners

open Vive.Core.IR (Arg)

inductive Operation where
  | vector (op : Vectors.Operation)
  | allocate (mode : Setup) (dst : Nat) (words : Arg) (yes no : String)
  | fromWords (dst : Nat) (items : List Arg) (yes no : String)
  | store (owner : Nat) (idx value : Arg) (yes : String) (no : Option String)
  | load (dst owner : Nat) (idx : Arg) (yes : String) (no : Option String)
  | drop (owner : Nat) (next : String)
  deriving Repr, DecidableEq

def Operation.destination : Operation → Nat
  | .vector op => op.destination
  | .allocate _ d .. | .fromWords d .. | .store d .. | .load d .. | .drop d .. => d

def Operation.second : Operation → Option Nat
  | .vector (.take _ d ..) | .vector (.exchange _ _ (.slot d) ..) => some d
  | _ => none

end Vive.C.Mapped.Owners
