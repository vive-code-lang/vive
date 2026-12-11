-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.StoredWordPlan
import Vive.Core.Difference.Comparison

/-! Evidence for a comparison replaced with an unconditional edge in
    the C text. One case compares an operand with a sum just computed
    on every incoming edge, whose addends have known upper bounds. -/
namespace Vive.Core.Native.ScalarC.Branches

def reaches (pc : Nat) : Instr → Bool
  | .jump dest => dest == pc
  | .step _ yes no => yes == pc || no == pc
  | _ => false

def intervals (plan : StoredWord.Plan q) (site : Nat) (x y : Arg) : Bool :=
  match plan.upper? site x, plan.upper? site y with
  | some a, some b => a + b < 2^64
  | _,_ => false

def fitsSum (plan : StoredWord.Plan q) (site : Nat) (x y : Arg) : Bool :=
  intervals plan site x y || GapPlan.Comparison.safe q site x y

abbrev Fits := Nat → Arg → Arg → Bool

def addend (fits : Fits) (site : Nat) (left right : Arg) : Instr → Bool
  | .step (.bin .add dst x y) .. =>
    right == .reg dst && (left == x || left == y) && fits site x y
  | _ => false

/-- The addition could occupy different instruction sites on different
    incoming edges. At each one the same comparison relates an addend
    to the stored sum. -/
def followsAdd (q : CheckedProc) (fits : Fits) (pc : Nat) (left right : Arg) : Bool :=
  pc != 0 && Analysis.Indexed.allArray q.code fun site ins =>
    !reaches pc ins || addend fits site left right ins

def afterAdd (plan : StoredWord.Plan q) := followsAdd q (fitsSum plan)

def decision (plan : StoredWord.Plan q) (pc : Nat) (cmp : Cmp) (x y : Arg) : Option Bool :=
  plan.comparison? pc cmp x y <|>
    if cmp = .le ∧ afterAdd plan pc x y then some true else GapPlan.Comparison.decideAt q pc cmp x y

end Vive.Core.Native.ScalarC.Branches
