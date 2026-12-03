-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Direct
import Vive.Compiler.Correspondence.Link
import Vive.Analysis.Reachable

/-! Follow the control-flow edges of the prepared graph. A mark records
whether any saved word may remain. At a removed restore the original
machine must take its empty edge. At a fused save the next source
instruction must pop exactly that bank into the target destination. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Correspondence
open Analysis.Reachable

abbrev Mark := Nat × Bool

def dirty (old : Bool) : Instr → Bool
  | .step (.bank (.save ..)) .. => true
  | _ => old

def edges (q : CheckedProc) (m : Mark) : Result (List Mark) :=
  .ok <| match q.code[m.1]? with
    | some i => i.successors.map (·,dirty m.2 i)
    | none => []

abbrev Visits (q : CheckedProc) (pc : Nat) (full : Bool) := Reach [(0,false)] (edges q) (pc,full)

theorem Visits.entry : Visits q 0 false := .root (by simp)

theorem Visits.next (seen : Visits q pc full) (site : q.code[pc]? = some i) (yes : j ∈ i.successors) :
    Visits q j (dirty full i) := by
  apply Reach.step seen (show edges q (pc,full) = .ok (i.successors.map (·,dirty full i)) by simp [edges,site])
  exact List.mem_map.mpr ⟨_,yes,rfl⟩

def scalar (op : Op) := BankLifetime.ordinary op || (BankLifetime.destinations op).isSome

def Pair (a : CheckedProc) (k : Nat) (x : Arg) (next : Nat) (out : Instr) : Prop :=
  match a.code[next]?, out with
  | some (.step (.bank (.restore dst bank)) yes _), .step (.set dst' x') to_ _ =>
    dst < a.decl.slots.length ∧ bank = k ∧ dst' = dst ∧ x = x' ∧ yes = to_
  | _,_ => False

instance : Decidable (Pair a k x n out) := by unfold Pair; split <;> infer_instance

def Rule (a : CheckedProc) (full : Bool) (before after : Instr) : Prop :=
  match before with
  | .ret _ | .jump _ | .step .choice .. => before = after
  | .step (.bank (.save k x)) y _ => k < a.decl.slots.length ∧ (Pair a k x y after ∨ before = after)
  | .step (.bank (.restore d k)) _ n =>
    d < a.decl.slots.length ∧ k < a.decl.slots.length ∧ ((full = false ∧ after = .jump n) ∨ before = after)
  | .step op .. => scalar op = true ∧ before = after
  | _ => False

instance : Decidable (Rule a full i j) := by unfold Rule; split <;> infer_instance

def accepts (a b : CheckedProc) (pc : Nat) (full : Bool) :=
  match a.code[pc]?,b.code[pc]? with
  | some i,some j => decide (Rule a full i j)
  | _,_ => false

theorem accepted (ok : accepts a b pc full) :
    ∃ i j, a.code[pc]? = some i ∧ b.code[pc]? = some j ∧ Rule a full i j := by
  unfold accepts at ok
  split at ok
  · rename_i i j x y
    exact ⟨i,j,x,y,of_decide_eq_true ok⟩
  · contradiction

structure Body (a b : CheckedProc) : Prop where
  layout : Link.SameFrame a.decl b.decl
  all : ∀ pc full, Visits b pc full → accepts a b pc full = true

def checkBody (a b : CheckedProc) : Option (PLift (Body a b)) :=
  if layout : Link.SameFrame a.decl b.decl then
    match found : reachableFromRoots [(0,false)] (edges b) with
    | .ok pcs =>
      if points : ∀ m ∈ pcs, accepts a b m.1 m.2 = true then
        some ⟨layout,fun pc full visited => points (pc,full) (((reachableFromRoots_exact found).2.1 _).mpr visited)⟩
      else none
    | .error _ => none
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
