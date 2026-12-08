-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Memory

structure Span (Region : Type := Nat) where
  alloc : Region
  start : Nat
  len : Nat
  deriving DecidableEq, Repr

inductive Mode where
  | read | write
  deriving DecidableEq, Repr

structure Loan (Region : Type := Nat) where
  span : Span Region
  mode : Mode
  deriving DecidableEq, Repr

inductive Action where
  | load
  | store (value : Nat)
  deriving DecidableEq, Repr

structure Instr where
  index : Nat
  action : Action
  deriving DecidableEq, Repr

inductive Program where
  | skip
  | access (op : Instr)
  | seq (first second : Program)
  | fork (a : Loan) (left : Program) (b : Loan) (right : Program)
  deriving Repr

end Vive.Memory
