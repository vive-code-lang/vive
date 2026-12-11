-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! A terminal action and the identity it discharged. -/

namespace Vive.Resource

inductive Terminal where
  | finish
  | dispose
  | abort
  deriving DecidableEq, Repr

structure Receipt where
  id : Nat
  action : Terminal
  deriving DecidableEq, Repr

end Vive.Resource
