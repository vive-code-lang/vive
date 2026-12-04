-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Motion.Solver

/-! Check the equations which hold at every decoded label. A private
    update executes only within its declared suffix. Each ordinary
    edge either preserves the required words or establishes the
    recorded equation from its own assignment. -/
namespace Vive.C.Views.Motion
open Scalar (Place Expr)
open Scalar.Motion (Memo Need)

def Batch.keys (b : Batch) := b.writes.map Write.key

abbrev Batch.bounds (b : Batch) (vars : Vars) (n : Need) :=
  (∀ k ∈ b.keys, vars.length ≤ address vars k ∧ address vars k < vars.length + b.count) ∧
  (if b.start then n.saved = [] else ∀ k ∈ b.keys, k ∈ n.saved.map Memo.key) ∧
  (∀ p ∈ n.inputs, ordinary vars p)

abbrev ValidBatch (b : Batch) (vars : Vars) (n d : Need) :=
  b.bounds vars n ∧ Scalar.Motion.Batch b.keys (address vars) d n (b.writes.map Write.action)

def phase : Block → Option Batch
  | .calculation (.batch b) => some b
  | _ => none
def passive (b : Block) := !(b matches .assign .. | .calculation (.saved _) | .calculation (.batch _))

def Rule (vars : Vars) (plan : Plan) (loc : String) (b : Block) : Prop :=
  match phase b with
  | some stage => ValidBatch stage vars (plan.need loc) (plan.need stage.target)
  | none => ∀ l ∈ b.targets, Carries vars b (plan.need loc) (plan.need l)

def inspect (vars : Vars) (plan : Plan) (loc : String) (b : Block) : Except String (PLift (Rule vars plan loc b)) :=
  match tag : phase b with
  | some t =>
    if data : t.bounds vars (plan.need loc) then
      match Scalar.Motion.Batch.check t.keys (address vars) (plan.need t.target) (plan.need loc) (t.writes.map Write.action) with
      | some checked => .ok ⟨by rw [Rule,tag]; exact ⟨data,checked.down⟩⟩
      | none => .error s!"{loc}: unmet motion batch equations"
    else .error s!"{loc}: undeclared motion operand"
  | none =>
    if h : ∀ l ∈ b.targets, Carries vars b (plan.need loc) (plan.need l) then .ok ⟨by rw [Rule,tag]; exact h⟩
    else .error s!"{loc}: motion equation cannot cross an ordinary write"

abbrev Valid (plan : Plan) (w : Worker) := ∀ row ∈ w.blocks, Rule w.vars plan row.1 row.2

theorem unused (w : Worker) (none_ : ¬uses w) : Valid empty w := by
  intro row hit
  have h : phase row.2 = none := by
    unfold phase
    split
    · rename_i x eq
      apply False.elim
      apply none_
      exact List.any_eq_true.mpr ⟨row,hit,by simp [eq]⟩
    · rfl
  simp [Rule,h,empty,Carries]

def certify (plan : Plan) (w : Worker) : Except String (PLift (Valid plan w)) := each w.blocks
where
  each : (rows : List (String × Block)) → Except String (PLift (∀ row ∈ rows, Rule w.vars plan row.1 row.2))
    | [] => .ok ⟨by simp⟩
    | x :: xs => do
      let h ← inspect w.vars plan x.1 x.2
      let t ← each xs
      return ⟨List.forall_mem_cons.mpr ⟨h.down,t.down⟩⟩

/-- A private equation holds a full word. Its ordinary expression
    explicitly extends any 32-bit object before computing at word width. -/
inductive Spelling (vars : Vars) : Expr → Expr → Prop where
  | plain (ok : Primary vars e) : Spelling vars e e
  | widen (ok : physical vars p) : Spelling vars (.load (.outer p)) (.cast .u64 (.load (.outer p)))
  | binary (x : Spelling vars a a') (y : Spelling vars b b') : Spelling vars (.binary op a b) (.binary op a' b')

def extend (vars : Vars) (e : Expr) : Option {v // Spelling vars e v} :=
  if h : Primary vars e then some ⟨e,.plain h⟩ else
  match e with
  | .load (.outer p) => if h : physical vars p then some ⟨_,.widen h⟩ else none
  | .binary op x y => do
    let a ← extend vars x
    let b ← extend vars y
    return ⟨.binary op a.val b.val,.binary a.property b.property⟩
  | _ => none

abbrev Reload (n : Need) (u : Use) (e : Expr) := ∃ m ∈ n.saved, m.key = u.key ∧ n.projection (some e) m = e

end Vive.C.Views.Motion
