-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Runtime
import Vive.C.Scalar.Ordered.Trips.Formula

/-! Validate every arm of the selected runtime count helper. Each
    accepted arm includes the shared suffix with the pointer write
    and the final range test. -/
namespace Vive.C.Scalar.Ordered.Trips
open Vive.C.Views.Runtime (Body)
open Vive.Core.IR (WordRelation)
open Runtime.Expected (failed set first limit finish down step one full variable_)
namespace Expected

def live (reverse inclusive : Bool) : Expr :=
  if reverse then .binary (if inclusive then .ge else .gt) first limit else Forward.active inclusive first limit

def quotient (reverse inclusive : Bool) :=
  if reverse then Forward.quotient inclusive limit first step else Forward.quotient inclusive first limit step

def reject (reverse : Bool) := if reverse then Expr.unary .logicalNot down else down

def comparison (reverse inclusive : Bool) : Body :=
  let q := quotient reverse inclusive
  let count := if inclusive then set q (.branch full failed (set (.binary .add Runtime.Expected.k one) Runtime.Expected.finish))
    else set (.binary .add one q) Runtime.Expected.finish
  .branch (live reverse inclusive) (.branch (reject reverse) failed count) Runtime.Expected.finish

def distance := variable_ "distance"
def diff := Expr.cond down (.binary .sub first limit) (.binary .sub limit first)
def mismatch := Expr.binary .ne down (.binary .gt first limit)

def seek : Body :=
  let store := set (.binary .div distance step) Runtime.Expected.finish
  let body := Body.bind (.name "distance") .word diff (.branch (.binary .rem distance step) failed store)
  .branch (.binary .ne first limit) (.branch mismatch failed body) Runtime.Expected.finish

def arm : WordRelation → Body
  | .less => comparison false false
  | .atMost => comparison false true
  | .greater => comparison true false
  | .atLeast => comparison true true
  | .equal => set (.binary .eq first limit) Runtime.Expected.finish
  | .different => seek

end Expected

private def relations : List WordRelation := [.equal,.different,.less,.atMost,.greater,.atLeast]

structure Checked (header : String) extends Runtime.Checked header where
  all : ∀ r, library.arms.lookup r = some (Expected.arm r)

def inspect? (header : String) : Option (Checked header) := do
  let lib ← Runtime.inspect? header
  if h : ∀ r ∈ relations, lib.library.arms.lookup r = some (Expected.arm r) then
    return ⟨lib,fun r => h r (by cases r <;> simp [relations])⟩
  none

def Checked.run (c : Checked header) := c.library.call

end Vive.C.Scalar.Ordered.Trips
