-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Rules
import Vive.Core.Native.ScalarC.Words
import Vive.Core.StoredWordThreshold

/-! Reuse the word validator for masks lowered to 32 bits and for
    a branch decided by the forward stored-value analysis. -/
namespace Vive.Core.Native.ViewC.Group
open ScalarC.Workers (Formula Bounds decided)
open C.Views (Vars Block)

def homes (vars : Vars) : ScalarC.Homes :=
  ⟨fun i => ((vars[i]?).map (·.place)).filter (fun p => C.Views.word? vars p == some i),fun _ => false⟩

def edge (bounds : Bounds q) (pc : Nat) (cmp : Cmp) (x y : Arg) (yes no : Nat) :=
  decided bounds pc cmp x y yes no <|>
    (StoredWord.Threshold.decision q pc cmp x y).map fun take => if take then yes else no

inductive Scalar (q : CheckedProc) (pc : Nat) (vars : Vars) : Instr → Block → Prop where
  | known (bounds : Bounds q) (hit : edge bounds pc cmp x y yes no = some dst) :
      Scalar q pc vars (.step (.cmp cmp x y) yes no) (.jump (C.label dst))
  | masked (eq : (Formula.binary .band x y).mask32At (homes vars) = some e)
      (binding : C.Views.word? vars target = some k) :
      Scalar q pc vars (.step (.bin .band k x y) yes no) (.assign target e (C.label yes))

def inspectScalar (bounds : Bounds q) (pc : Nat) (vars : Vars) (ins : Instr) (b : Block) :
    Option (PLift (Scalar q pc vars ins b)) :=
  match ins,b with
  | .step (.cmp cmp x y) yes no,.jump label =>
    match hit : edge bounds pc cmp x y yes no with
    | some dst => if same : C.label dst = label then some ⟨same ▸ Scalar.known bounds hit⟩ else none
    | none => none
  | .step (.bin .band k x y) yes _,.assign target e label =>
    if ok : (Formula.binary .band x y).mask32At (homes vars) = some e ∧
        C.Views.word? vars target = some k ∧ C.label yes = label then
      some ⟨ok.2.2 ▸ Scalar.masked ok.1 ok.2.1⟩
    else none
  | _,_ => none

end Vive.Core.Native.ViewC.Group
