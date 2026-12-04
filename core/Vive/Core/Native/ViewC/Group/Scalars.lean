-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Rules
import Vive.Core.Native.ViewC.Group.Intervals
import Vive.Core.Native.ScalarC.Words
import Vive.Core.StoredWordThreshold

/-! Reuse the scalar word validator for arithmetic, shifts, eager
    selection and narrower formulas within mixed workers. The
    place map retains their physical unsigned widths. -/
namespace Vive.Core.Native.ViewC.Group
open ScalarC.Workers (Formula Bounds decided)
open C.Views (Vars Block)

def raw (vars : Vars) : ScalarC.Homes :=
  ⟨fun i => ((vars[i]?).map (·.place)).filter (fun p => C.Views.number? vars p == some i),fun _ => false⟩

def homes (vars : Vars) := { raw vars with widen := C.Views.word32 vars }

abbrev presented (vars : Vars) (a : Arg) (e : C.Scalar.Expr) :=
  (homes vars).arg a = some e ∨ (raw vars).arg a = some e

def tested (vars : Vars) (cmp : Cmp) (a b : Arg) : C.Scalar.Expr → Prop
  | .binary op left right => op = ViewC.compare cmp ∧ presented vars a left ∧ presented vars b right
  | _ => False
instance : Decidable (tested vars cmp a b e) := by unfold tested; split <;> infer_instance

abbrev Generated (q : CheckedProc) (pc : Nat) (vars : Vars) (form : Formula) (e : C.Scalar.Expr) :=
  ScalarC.Workers.Rendered q pc (homes vars) (raw vars) form e ∨ ScalarC.Workers.Rendered q pc (homes vars) (homes vars) form e

private def formula (plan : Bounds q) (pc : Nat) (vars : Vars) (form : Formula) (e : C.Scalar.Expr) :
    Option (PLift (Generated q pc vars form e)) := do
  if let some rule := ScalarC.Workers.checkTarget plan pc (homes vars) (raw vars) form e then return ⟨.inl rule.down⟩
  let rule ← ScalarC.Workers.checkTarget plan pc (homes vars) (homes vars) form e
  return ⟨.inr rule.down⟩

def storable (plan : Bounds q) (vars : Vars) (pc dst : Nat) :=
  !C.Views.word32 vars dst || (plan.get.upper? pc (.reg dst)).any (· < 2^32)

def edge (bounds : Bounds q) (pc : Nat) (cmp : Cmp) (x y : Arg) (yes no : Nat) :=
  decided bounds pc cmp x y yes no <|>
    (StoredWord.Threshold.decision q pc cmp x y).map fun take => if take then yes else no

def storableWith (rows : Rows) (plan : Bounds q) (vars : Vars) (pc dst : Nat) :=
  storable plan vars pc dst || bounded rows pc (.reg dst) (2^32)

def edgeWith (rows : Rows) (bounds : Bounds q) (pc : Nat) (cmp : Cmp) (x y : Arg) (yes no : Nat) :=
  edge bounds pc cmp x y yes no <|> (branch rows pc cmp x y).map (fun flag => if flag then yes else no)

inductive ScalarWith (rows : Rows) (q : CheckedProc) (pc : Nat) (vars : Vars) : Instr → Block → Prop where
  | known (bounds : Bounds q) (hit : edgeWith rows bounds pc cmp x y yes no = some dst) :
      ScalarWith rows q pc vars (.step (.cmp cmp x y) yes no) (.jump (C.label dst))
  | compared (h : tested vars cmp x y test_) :
      ScalarWith rows q pc vars (.step (.cmp cmp x y) yes no) (.branch test_ (C.label yes) (C.label no))
  | copied (plan : Bounds q) (stores : storableWith rows plan vars yes dst)
      (binding : C.Views.number? vars target = some dst) (input : presented vars arg val) :
      ScalarWith rows q pc vars (.step (.set dst arg) yes no) (.assign target val (C.label yes))
  | moved (plan : Bounds q) (stores : storableWith rows plan vars yes dst)
      (binding : C.Views.number? vars target = some dst) (input : presented vars (.reg src) val)
      (word : (q.decl.slots[src]?).map (·.ty) = some .word) :
      ScalarWith rows q pc vars (.step (.move src dst) yes no) (.assign target val (C.label yes))
  | assigned (w : ScalarC.Workers.Write op) (plan : Bounds q) (stores : storableWith rows plan vars yes w.dst)
      (rule : Generated q pc vars w.formula e)
      (binding : C.Views.number? vars target = some w.dst) :
      ScalarWith rows q pc vars (.step op yes no) (.assign target e (C.label yes))

abbrev Scalar := ScalarWith blank

def inspectScalarWith (rows : Rows) (bounds : Bounds q) (pc : Nat) (vars : Vars) (ins : Instr) (b : Block) :
    Option (PLift (ScalarWith rows q pc vars ins b)) :=
  match ins,b with
  | .step (.cmp cmp x y) yes no,.jump label =>
    match hit : edgeWith rows bounds pc cmp x y yes no with
    | some dst => if same : C.label dst = label then some ⟨same ▸ ScalarWith.known bounds hit⟩ else none
    | none => none
  | .step (.cmp cmp x y) yes no,.branch cond_ l r =>
    if ok : tested vars cmp x y cond_ ∧ C.label yes = l ∧ C.label no = r then
      some ⟨ok.2.1 ▸ ok.2.2 ▸ ScalarWith.compared ok.1⟩
    else none
  | .step (.set dst arg) yes _,.assign target val l =>
    if ok : storableWith rows bounds vars yes dst ∧ C.Views.number? vars target = some dst ∧ presented vars arg val ∧ C.label yes = l then
      some ⟨ok.2.2.2 ▸ ScalarWith.copied bounds ok.1 ok.2.1 ok.2.2.1⟩
    else none
  | .step (.move src dst) yes _,.assign target val l =>
    if ok : storableWith rows bounds vars yes dst ∧ C.Views.number? vars target = some dst ∧
        presented vars (.reg src) val ∧ (q.decl.slots[src]?).map (·.ty) = some .word ∧ C.label yes = l then
      some ⟨ok.2.2.2.2 ▸ ScalarWith.moved bounds ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1⟩
    else none
  | .step op yes _,.assign target e label => do
    let w ← ScalarC.Workers.writes op
    if ok : C.Views.number? vars target = some w.dst ∧ storableWith rows bounds vars yes w.dst ∧ C.label yes = label then
      let rule ← formula bounds pc vars w.formula e
      return ⟨ok.2.2 ▸ ScalarWith.assigned w bounds ok.2.1 rule.down ok.1⟩
    else none
  | _,_ => none

def inspectScalar (bounds : Bounds q) := inspectScalarWith blank bounds
end Vive.Core.Native.ViewC.Group
