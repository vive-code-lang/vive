-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Rules
import Vive.Core.Native.ScalarC.Words
import Vive.Core.StoredWordThreshold

/-! Reuse the scalar word validator for arithmetic, shifts, eager
    selection and narrower formulas within mixed workers. The
    place map contains their uint64_t objects. -/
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
  | assigned (w : ScalarC.Workers.Write op)
      (rule : ScalarC.Workers.Rendered q pc (homes vars) (homes vars) w.formula e)
      (binding : C.Views.word? vars target = some w.dst) :
      Scalar q pc vars (.step op yes no) (.assign target e (C.label yes))

def inspectScalar (bounds : Bounds q) (pc : Nat) (vars : Vars) (ins : Instr) (b : Block) :
    Option (PLift (Scalar q pc vars ins b)) :=
  match ins,b with
  | .step (.cmp cmp x y) yes no,.jump label =>
    match hit : edge bounds pc cmp x y yes no with
    | some dst => if same : C.label dst = label then some ⟨same ▸ Scalar.known bounds hit⟩ else none
    | none => none
  | .step op yes _,.assign target e label => do
    let w ← ScalarC.Workers.writes op
    if ok : C.Views.word? vars target = some w.dst ∧ C.label yes = label then
      let rule ← ScalarC.Workers.checkTarget bounds pc (homes vars) (homes vars) w.formula e
      return ⟨ok.2 ▸ Scalar.assigned w rule.down ok.1⟩
    else none
  | _,_ => none

end Vive.Core.Native.ViewC.Group
