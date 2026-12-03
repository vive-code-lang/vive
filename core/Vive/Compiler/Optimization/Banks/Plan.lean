-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Direct
import Vive.Compiler.Correspondence.Scheduling.Plan
import Vive.Compiler.Correspondence.Homes
import Vive.Compiler.Optimization.Banks.StackFlow

/-! Follow the control-flow edges of the prepared graph. A mask records
the bank positions that may have saved words. At a removed restore the original
machine must take its empty edge. At a fused save the next source
instruction must pop exactly that bank into the target destination. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Correspondence

def passive (op : Op) := BankLifetime.ordinary op || (BankLifetime.destinations op).isSome

def scalar : Op → Bool
  | .drop _ => true
  | op => passive op

abbrev aliases := Frame.Homes.known

def Kept (facts : Frame.Homes.Facts) (k : Nat) (x : Arg) (next : Nat) (out : Instr) : Prop :=
  match out with
  | .step (.bank (.save bank y)) yes _ => bank = k ∧ Frame.Homes.sameWord facts x y = true ∧ yes = next
  | _ => False

instance : Decidable (Kept facts k x n out) := by unfold Kept; split <;> infer_instance

def chooseLiteral (facts : Frame.Homes.Facts) (f : Cmp) (x y : Arg) (ok no : Nat) :=
  match Frame.Homes.original facts x,Frame.Homes.original facts y with
  | .lit a,.lit b => some (if f.eval a b then ok else no)
  | _,_ => none

def Pair (a : CheckedProc) (facts : Frame.Homes.Facts) (k : Nat) (x : Arg) (next : Nat) (out : Instr) : Prop :=
  match a.code[next]?, out with
  | some (.step (.bank (.restore dst bank)) yes _), .step (.set dst' x') to_ _ =>
    dst < a.decl.slots.length ∧ bank = k ∧ dst' = dst ∧ Frame.Homes.sameWord facts x x' = true ∧ yes = to_
  | _,_ => False

instance : Decidable (Pair a facts k x n out) := by unfold Pair; split <;> infer_instance

def Rule (a b : CheckedProc) (pc : Nat) (full : Mask) (before after : Instr) : Prop :=
  match before with
  | .ret _ | .jump _ | .step .choice .. | .step (.alloc ..) .. => before = after
  | .step (.bank .cleanup) .. => before = after ∧ Scheduling.bankLayout a.decl = Scheduling.bankLayout b.decl
  | .step (.bank (.save k x)) y _ => k < a.decl.slots.length ∧ (Pair a (aliases b pc) k x y after ∨ Kept (aliases b pc) k x y after)
  | .step (.bank (.restore d k)) _ n =>
    d < a.decl.slots.length ∧ k < a.decl.slots.length ∧ ((k ∉ full ∧ after = .jump n) ∨ before = after)
  | .step (.cmp f x y) ok no => before = after ∨ (chooseLiteral (aliases b pc) f x y ok no).map IR.Instruction.jump = some after
  | .step op .. => scalar op = true ∧ before = after
  | _ => False

instance : Decidable (Rule a b pc full i j) := by unfold Rule; split <;> infer_instance

def accepts (a b : CheckedProc) (pc : Nat) (full : Mask) :=
  match a.code[pc]?,b.code[pc]? with
  | some i,some j => decide (Rule a b pc full i j)
  | _,_ => false

theorem accepted (ok : accepts a b pc full) :
    ∃ i j, a.code[pc]? = some i ∧ b.code[pc]? = some j ∧ Rule a b pc full i j := by
  unfold accepts at ok
  split at ok
  · rename_i i j x y
    exact ⟨i,j,x,y,of_decide_eq_true ok⟩
  · contradiction

structure Body (a b : CheckedProc) : Prop where
  layout : Link.SameFrame a.decl b.decl
  all : ∀ pc full, Visits b pc full → accepts a b pc full = true

private theorem Rule.narrow (ok : Rule a b pc full i j) (h : Covers full held) : Rule a b pc held i j := by
  cases i <;> try exact ok
  case step op y n =>
    cases op <;> try exact ok
    case bank op =>
      cases op <;> try exact ok
      obtain ⟨dst,k,empty|same⟩ := ok
      · exact ⟨dst,k,.inl ⟨fun known => empty.1 (h _ known),empty.2⟩⟩
      · exact ⟨dst,k,.inr same⟩

private theorem narrower (ok : accepts a b pc full) (h : Covers full held) : accepts a b pc held := by
  obtain ⟨_,_,l,r,rule⟩ := accepted ok
  simp only [accepts,l,r,decide_eq_true_eq]
  exact rule.narrow h

def checkBody (a b : CheckedProc) : Option (PLift (Body a b)) :=
  if layout : Link.SameFrame a.decl b.decl then
    match found : solve b with
    | some table =>
      if points : ∀ i : Fin table.size, table[i.val].all (accepts a b i.val) then
        some ⟨layout,by
          intro pc held seen
          obtain ⟨full,hit,h⟩ := seen.facts found
          obtain ⟨idx,val⟩ := Array.getElem?_eq_some_iff.mp (Option.join_eq_some.mp hit)
          exact narrower (by simpa [val] using points ⟨pc,idx⟩) h⟩
      else none
    | none => none
  else none

structure Certificate (p q : Checked) (name : String) where
  before : CheckedProc
  after : CheckedProc
  source : p.findProc? name = some before
  target : q.findProc? name = some after
  accepted : Body before after

def inspect (p q : Checked) (name : String) : Option (Certificate p q name) :=
  match left : p.findProc? name, right : q.findProc? name with
  | some a,some b => (checkBody a b).map fun body => ⟨a,b,left,right,body.down⟩
  | _,_ => none

end Vive.Compiler.Optimization.Banks
