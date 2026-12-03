-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Std.Manifest

/-!
# The C host of a closed service

After configuration, the wrapper zero-initializes its worker slots and
row table. It passes pointers to the selected worker, handles its
status, and optionally publishes rows and library observations.
-/
namespace Vive.C.Service

inductive TypeName where
  | word | owner
  deriving DecidableEq, Repr

structure Argument where
  index : Nat
  ty : TypeName
  deriving DecidableEq, Repr

structure Invocation where
  symbol : String
  banks : Option (List Nat)
  slots : List Nat
  deriving DecidableEq, Repr

inductive Cleanup where
  | rows (count : Nat)
  | saved (index : Nat)
  deriving DecidableEq, Repr

inductive Success where
  | positive | nonzero
  deriving DecidableEq, Repr

inductive Exit where
  | zero | status
  deriving DecidableEq, Repr

structure Disclosure where
  yes : List Bool
  no : List Bool
  copies : List (Nat × Nat)
  collect : Nat
  count : Nat
  libraries : List Std.Library
  deriving DecidableEq, Repr

structure Wrapper where
  environment : Bool
  channel : Option (Bool × Bool)
  arguments : List Argument
  extent : Nat
  initial : Nat
  call : Invocation
  fault : Option (List Cleanup)
  test : Success
  disclosure : Option Disclosure
  cleanup : List Cleanup
  exit : Exit
  deriving DecidableEq, Repr

end Vive.C.Service
