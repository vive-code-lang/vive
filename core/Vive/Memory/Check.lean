-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Syntax

/-! Check the loans in a tree of accesses and enumerate its leaf events.
The heap model and native lowering use the same span coordinates. -/

namespace Vive.Memory

abbrev Address := Nat × Nat
abbrev Layout := Array Nat

namespace Span

variable {α : Type}

def addr (s : Span α) (i : Nat) : α × Nat := (s.alloc, s.start + i)

/-- Offsets and lengths count cells in a common address unit. -/
def disjoint (a b : Span α) : Prop :=
  a.alloc ≠ b.alloc ∨ a.len = 0 ∨ b.len = 0 ∨
  a.start + a.len ≤ b.start ∨ b.start + b.len ≤ a.start

instance [DecidableEq α] (a b : Span α) : Decidable (a.disjoint b) := by unfold disjoint; infer_instance

def within (child parent : Span α) : Prop :=
  child.alloc = parent.alloc ∧ parent.start ≤ child.start ∧
    child.start + child.len ≤ parent.start + parent.len

instance [DecidableEq α] (child parent : Span α) : Decidable (child.within parent) := by
  unfold within; infer_instance

def fits (s : Span) (sizes : Layout) : Prop :=
  match sizes[s.alloc]? with
  | some cap => s.start + s.len ≤ cap
  | none => False

instance (s : Span) (sizes : Layout) : Decidable (s.fits sizes) := by
  unfold fits; split <;> infer_instance

end Span

/-- Exclusive access can read or write. Shared access can only read. -/
def Loan.grants (l : Loan α) (m : Mode) : Prop := l.mode = .write ∨ m = .read

instance (l : Loan α) (m : Mode) : Decidable (l.grants m) := by unfold Loan.grants; infer_instance

def Loan.compatible (a b : Loan α) : Prop :=
  a.span.disjoint b.span ∨ (a.mode = .read ∧ b.mode = .read)

instance [DecidableEq α] (a b : Loan α) : Decidable (a.compatible b) := by unfold Loan.compatible; infer_instance

/-- Borrowing may narrow the range and downgrade exclusive access to shared access. -/
def Loan.reborrow (child parent : Loan α) : Prop :=
  child.span.within parent.span ∧ parent.grants child.mode

instance [DecidableEq α] (child parent : Loan α) : Decidable (child.reborrow parent) := by
  unfold Loan.reborrow; infer_instance

def Action.mode : Action → Mode
  | .load => .read
  | .store _ => .write

structure Event where
  addr : Address
  action : Action
  deriving DecidableEq, Repr

def Instr.erase (op : Instr) (l : Loan) : Event := ⟨l.span.addr op.index, op.action⟩

def Loan.allows (l : Loan) (op : Instr) : Prop :=
  op.index < l.span.len ∧ l.grants op.action.mode

instance (l : Loan) (op : Instr) : Decidable (l.allows op) := by unfold Loan.allows; infer_instance

namespace Program

/-- At a fork both loans must come from this parent. Only the child loans are in
scope in their respective branches. A sequential continuation uses the parent again. -/
def check (p : Program) (l : Loan) : Bool :=
  match p with
  | .skip => true
  | .access op => decide (l.allows op)
  | .seq p q => p.check l && q.check l
  | .fork a p b q =>
    decide (a.reborrow l ∧ b.reborrow l ∧ a.compatible b) && p.check a && q.check b

def checkRoot (p : Program) (sizes : Layout) (root : Loan) : Bool :=
  decide (root.span.fits sizes) && p.check root

/-- All leaf events. This is a footprint enumeration, independent of execution order. -/
def events (p : Program) (l : Loan) : List Event :=
  match p with
  | .skip => []
  | .access op => [op.erase l]
  | .seq p q => p.events l ++ q.events l
  | .fork a p b q => p.events a ++ q.events b

end Program
end Vive.Memory
