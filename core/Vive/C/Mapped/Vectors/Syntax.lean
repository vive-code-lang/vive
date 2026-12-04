-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

/-! Worker operations on a dense vector of uint64_t. -/
namespace Vive.C.Mapped.Vectors

open Vive.Core.IR (Arg)

structure Range where
  first : Arg
  stop : Arg
  dest : Option Arg
  deriving Repr, DecidableEq

inductive Target where
  | slot (index : Nat)
  | cell (index : Arg)
  deriving Repr, DecidableEq

inductive Operation where
  | exchange (vector : Nat) (idx : Arg) (other : Target) (yes no : String)
  | within (dst : Nat) (range : Range) (yes no : String)
  | shrink (dst : Nat) (floor : Arg) (yes no : String)
  | reserve (dst : Nat) (count : Arg) (yes no : String)
  | init (dst : Nat) (count : Arg) (yes no : String)
  | capacity (dst src : Nat) (next : String)
  | put (src elem : Nat) (yes : String) (no : Option String)
  | take (src elem : Nat) (yes : String) (no : Option String)
  | releaseEmpty (src : Nat) (yes : String) (no : Option String)
  | drop (src : Nat) (symbol next : String)
  deriving Repr, DecidableEq

def Operation.destination : Operation → Nat
  | .put d .. | .take d .. | .releaseEmpty d .. | .exchange d .. | .within d .. | .shrink d .. | .reserve d .. | .init d .. | .capacity d .. | .drop d .. => d

def Operation.vector (op : Operation) := match op with
  | .capacity _ d .. => d
  | _ => op.destination

end Vive.C.Mapped.Vectors
