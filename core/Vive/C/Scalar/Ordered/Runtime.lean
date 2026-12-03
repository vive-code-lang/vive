-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Runtime.Parser

/-! The expression tree accepted for the offset function and the
two forward switch arms, including the common final guards and store. -/
namespace Vive.C.Scalar.Ordered.Runtime
open Vive.C.Views.Runtime (Body)
namespace Expected

def variable_ (name : String) := Expr.load (.outer (.name name))
def k := variable_ "k"
def first := variable_ "first"
def start := variable_ "start"
def limit := variable_ "limit"
def step := variable_ "step"
def down := variable_ "down"
def post := variable_ "post"
def one := Expr.literal .int 1
def maxWord := Forward.word Forward.maximum
def failed := Body.ret (.literal .int 0)
def full := Expr.binary .eq k maxWord

def space (negative base : Expr) := Expr.cond negative base (.binary .sub maxWord base)

def offset : Body :=
  let neg := variable_ "negative"
  let base := variable_ "base"
  let delta := variable_ "offset"
  .branch (.binary .gt delta (space neg base)) failed
    (.bind (output "value") .word (.cond neg (.binary .sub base delta) (.binary .add base delta)) (.ret one))

def room (base : Expr) := Expr.binary .div (space down base) step

def finish : Body :=
  .branch (.orElse (.binary .gt k (room first)) (.andAlso post full)) failed
    (.bind (output "count") .word (.binary .add k post)
      (.ret (.binary .le (.load (.outer (output "count"))) (room start))))

def set (rhs : Expr) := Body.bind (.name "k") .word rhs

def arm (inclusive : Bool) : Body :=
  let q := Forward.quotient inclusive first limit step
  let count := if inclusive then set q (.branch full failed (set (.binary .add k one) finish))
    else set (.binary .add one q) finish
  .branch (Forward.active inclusive first limit) (.branch down failed count) finish

end Expected

def Corresponds (l : Library) :=
  l.offset = Expected.offset ∧
  l.arms.lookup .less = some (Expected.arm false) ∧ l.arms.lookup .atMost = some (Expected.arm true)

instance (l : Library) : Decidable (Corresponds l) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

structure Checked (header : String) where
  library : Library
  parsed : Parser.library header = some library
  accepted : Corresponds library

def inspect? (header : String) : Option (Checked header) :=
  match h : Parser.library header with
  | none => none
  | some l => if shape : Corresponds l then some ⟨l,h,shape⟩ else none

end Vive.C.Scalar.Ordered.Runtime
