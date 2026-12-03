-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Visibility
import Vive.Compiler.Optimization.Scheduled.Replay.Rule
import Vive.Compiler.Optimization.Banks.Allocation

/-! Inspect the proposed slot differences and local operations. Bank
copies require visible owners and operands, calls preserve the projected
slots, and a return exposes the entire frame. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Correspondence.Scheduling (metadata Header)

abbrev plain := Banks.ordinaryInstruction

abbrev Covered (m : Hidden) (next : Positions) (y n : Nat) := m.covered (next y) ∧ m.covered (next n)
abbrev Exposed (m : Hidden) (dst : Nat) (off : Arg) (src : Nat) (start count : Arg) :=
  m.visible dst ∧ m.visible src ∧ Visibility.argument m.visible off ∧
  Visibility.argument m.visible start ∧ Visibility.argument m.visible count

def sends (m : Hidden) : Vive.Std.Operation → Bool
  | .sendWord _ i => m.visible i
  | _ => true

def Resource (names : Names) (a b : CheckedProc) (pc : Nat) (m : Hidden) (next : Positions) : Instr → Prop
  | .ret _ => m = []
  | .step .choice y n => Covered m next y n
  | .step (.protocol op) y n => ((Op.protocol op).canTakeFailure = true ∨ y = n) ∧ sends m op ∧ Covered m next y n
  | .step (.bank .cleanup) y _ => (swept b.decl m).covered (next y)
  | .step (.bank (.save k x)) y _ =>
    k < a.decl.slots.length ∧ Visibility.argument m.visible x ∧ m.covered (next y)
  | .step (.bank (.restore d k)) y n =>
    k < a.decl.slots.length ∧ d < a.decl.slots.length ∧ Covered m next y n
  | .step (.bank (.copy dst off src start len)) y n =>
    dst < a.decl.slots.length ∧ src < a.decl.slots.length ∧ Exposed m dst off src start len ∧ Covered m next y n
  | .step (.call name _ args []) y n =>
    (name,args.length) ∈ names.entries ∧ (∀ i ∈ args, m.visible i) ∧ Covered m next y n ∧
      (metadata a pc).grantCut = (metadata b pc).grantCut ∧ (metadata a pc).tailCall = (metadata b pc).tailCall
  | _ => False

instance : Decidable (Resource names a b pc m next i) := by unfold Resource; split <;> infer_instance

abbrev Allocated (m : Hidden) (next : Positions) (d y n : Nat) :=
  m.covered (next n) ∧ (next y).visible d ∧ (next n).visible d

inductive Rule (names : Names) (a b : CheckedProc) (pc : Nat) (next : Positions) (facts : Point) : Instr → Instr → Prop where
  | action (data : Local (next pc) next facts i j) (left : plain i) (right : plain j) : Rule names a b pc next facts i j
  | grant (ok : Resource names a b pc (next pc) next i) : Rule names a b pc next facts i i
  | allocate (lhs : Banks.Allocates a.decl op d true) (rhs : Banks.Allocates b.decl op' d true)
      (ok : Allocated (next pc) next d y n)
      (pair : Local (next pc) next facts (.step op y n) (.step op' y n)) :
      Rule names a b pc next facts (.step op y n) (.step op' y n)

private def check (names : Names) (a b : CheckedProc) (pc : Nat) (next : Positions) (facts : Point) (i j : Instr) :
    Option (PLift (Rule names a b pc next facts i j)) := do
  if grant : i = j ∧ Resource names a b pc (next pc) next i then
    return ⟨by rw [←grant.1]; exact .grant grant.2⟩
  let ordinary ← checkPlaces (next pc) next facts i j
  if valid : plain i ∧ plain j then return ⟨.action ordinary.down valid.1 valid.2⟩
  match i,j with
  | .step (.alloc d x) y n,.step (.alloc d' x') y' n' =>
    if valid : Allocated (next pc) next d y n ∧ d' = d ∧ y' = y ∧ n' = n then
      return ⟨by obtain ⟨marks,rfl,rfl,rfl⟩ := valid; exact .allocate .alloc .alloc marks ordinary.down⟩
    none
  | .step (.fromWords d _) y n,.step (.fromWords d' _) y' n' =>
    if valid : Allocated (next pc) next d y n ∧ d' = d ∧ y' = y ∧ n' = n then
      return ⟨by obtain ⟨marks,rfl,rfl,rfl⟩ := valid; exact .allocate .words .words marks ordinary.down⟩
    none
  | _,_ => none

def update (d : Proc) (m : Hidden) : Op → Hidden
  | .bank .cleanup => swept d m
  | op => updated m op

def positions (p : Checked) (a b : CheckedProc) : Positions :=
  Flow.row (differences a b (readings p a) (update b.decl))

abbrev Here (b : CheckedProc) (pc : Nat) := ∃ full, Banks.Visits {} b pc full

theorem Here.entry : Here b 0 := ⟨_,.entry⟩
theorem Here.next {next : Nat} (prior : Here b pc) (site : b.code[pc]? = some ins) (edge : next ∈ ins.successors) : Here b next := by
  obtain ⟨_,v⟩ := prior
  exact ⟨_,v.next site edge (Banks.allDirect rfl)⟩

abbrev Action (p : Checked) (names : Names) (a b : CheckedProc) (pc : Nat) (next : Positions) (facts : Point) (i j : Instr) :=
  Rule names a b pc next facts i j ∨ (names.replay = true ∧ Replay.Change p names a b pc (next pc) i j)

private def test (p : Checked) (names : Names) (a b : CheckedProc) (pc : Nat) (next : Positions) (facts : Point) (i j : Instr) :=
  (check names a b pc next facts i j).isSome || (names.replay && decide (Replay.Change p names a b pc (next pc) i j))

private theorem tested (ok : test p names a b pc next facts i j) : Action p names a b pc next facts i j := by
  rcases Bool.or_eq_true_iff.mp ok with base|other
  · exact .inl ((check names a b pc next facts i j).get base).down
  · obtain ⟨yes,proof⟩ := Bool.and_eq_true_iff.mp other
    exact .inr ⟨yes,of_decide_eq_true proof⟩

def Pointwise (p : Checked) (names : Names) (a b : CheckedProc) (pc : Nat) :=
  ∃ i j, a.code[pc]? = some i ∧ b.code[pc]? = some j ∧ Action p names a b pc (positions p a b) (validated p names a pc) i j

def node (p : Checked) (sites : Sites) (next : Positions) (names : Names) (a b : CheckedProc) (pc : Nat) :=
  match a.code[pc]?,b.code[pc]? with
  | some i,some j => test p names a b pc next (sites pc) i j
  | _,_ => false

theorem checked (hit : node p (validated p names a) (positions p a b) names a b pc) : Pointwise p names a b pc := by
  unfold node at hit
  split at hit
  · rename_i i j l r
    exact ⟨i,j,l,r,tested hit⟩
  · contradiction

structure Body (p : Checked) (names : Names) (a b : CheckedProc) : Prop where
  layout : Header a b
  sites : ∀ pc, Here b pc → Pointwise p names a b pc

def checkBody (p : Checked) (names : Names) (a b : CheckedProc) : Option (PLift (Body p names a b)) :=
  if layout : Header a b then
    match found : Banks.solve {} b with
    | some table =>
      let facts := validated p names a
      let masks := positions p a b
      if valid : ∀ i : Fin table.size, table[i.val].isSome → node p facts masks names a b i.val then
        some ⟨layout,by
          rintro pc ⟨_,seen⟩
          obtain ⟨_,hit,_⟩ := seen.facts found
          obtain ⟨idx,val⟩ := Array.getElem?_eq_some_iff.mp (Option.join_eq_some.mp hit)
          exact checked (valid ⟨pc,idx⟩ (by simp [val]))⟩
      else none
    | none => none
  else none

end Vive.Compiler.Optimization.Scheduled
