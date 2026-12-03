-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.WordAnswers

/-! An atom of a condition owns the interval that evaluates its
    operands and tests its value. Only a decisive branch can enter
    another atom. Refusal during evaluation can leave the condition. -/
namespace Vive.Compiler.Correspondence.Framed.Condition
open Core (Result Checked Instr)
open Surface (Expr)
open Frame.Order (Program)

abbrev Term := Expr × Atom Nat

def Tree.start : Tree Term → Nat
  | .atom (_,a) => a.first
  | .negate t => t.start
  | .join _ x _ => x.start

def Tree.stop : Tree Term → Nat
  | .atom (_,a) => a.last
  | .negate t => t.stop
  | .join _ _ y => y.stop

abbrev Atom.Inside (a : Atom Nat) (i : Nat) := a.first ≤ i ∧ i < a.last
abbrev Tree.Contains (t : Tree Term) (i : Nat) := t.start ≤ i ∧ i < t.stop

structure Leaf where
  term : Term
  yes : Nat
  no : Nat

def Leaf.next (l : Leaf) (status : Bool) := if status then l.yes else l.no

/-- An ordinary leaf ends in a comparison with possibly reversed
    successors. Membership can have several successful tests. -/
def Leaf.answer (l : Leaf) (i j : Nat) (result : Option Bool) : Option Bool :=
  match l.term.2.test? with
  | some (pc,rev) => if i = pc then result.map (xor rev) else none
  | none => if j = l.yes then some true else if j = l.no then some false else none

theorem Leaf.comparison (l : Leaf) (h : l.term.2.test? = some (pc,rev)) :
    l.answer i j r = some b ↔ i = pc ∧ ∃ v, r = some v ∧ xor rev v = b := by
  unfold answer
  rw [h]
  by_cases loc : i = pc <;> simp [loc,Option.map_eq_some']

def Leaf.Allowed (l : Leaf) (root : Tree Term) (i j : Nat) (result : Option Bool) :=
  match l.answer i j result with
  | some value => j = l.next value
  | none => l.term.2.Inside j ∨ ¬root.Contains j

instance : Decidable (Leaf.Allowed l root i j result) := by unfold Leaf.Allowed; split <;> infer_instance

def Leaf.Outgoing (l : Leaf) (tree : Tree Term) (g : Checked) (i : Nat) : Option Instr → Prop
  | some (.jump next) => l.Allowed tree i next none
  | some (.step op y n) => l.Allowed tree i y (some true) ∧
      (Alignment.refusal g g op = true → l.Allowed tree i n (some false))
  | _ => True

instance : Decidable (Leaf.Outgoing l tree g i ins) := by
  cases ins with
  | none => unfold Leaf.Outgoing; infer_instance
  | some op => cases op <;> unfold Leaf.Outgoing <;> infer_instance

abbrev Leaf.Valid (l : Leaf) (root : Tree Term) (p : Program) :=
  let a := l.term.2
  a.first < a.last ∧ a.agrees l.term.1 p = true ∧ ∀ i ∈ List.range' a.first (a.last-a.first), l.Outgoing root p.graph i (p.read i)

theorem Leaf.Valid.outgoing {l : Leaf} (v : l.Valid root p) (at_ : l.term.2.Inside i) :
    l.Outgoing root p.graph i (p.read i) :=
  v.2.2 i (List.mem_range'.mpr ⟨i-l.term.2.first,by have := at_.1; have := at_.2; omega,by have := at_.1; omega⟩)

def lhsYes (n : Bool) (rhs : Tree Term) (yes : Nat) := if n then rhs.start else yes
def lhsNo (n : Bool) (rhs : Tree Term) (no : Nat) := if n then no else rhs.start

def connect : Tree Term → Nat → Nat → Tree Leaf
  | .atom term,yes,no => .atom ⟨term,yes,no⟩
  | .negate x,yes,no => .negate (connect x no yes)
  | .join n x y,yes,no => .join n (connect x (lhsYes n y yes) (lhsNo n y no)) (connect y yes no)

theorem connect_shape (tree : Tree Term) (yes no : Nat) :
    (connect tree yes no).map (·.term.1) = tree.map Prod.fst := by
  induction tree generalizing yes no <;> simp [connect,Tree.map, *]

def Valid (root : Tree Term) (p : Program) : Tree Term → Nat → Nat → Prop
  | .atom x,y,n => Leaf.Valid ⟨x,y,n⟩ root p
  | .negate x,y,n => Valid root p x n y
  | .join k l r,y,n => l.stop = r.start ∧ Valid root p l (lhsYes k r y) (lhsNo k r n) ∧ Valid root p r y n

instance validDecidable (root : Tree Term) (p : Program) (t : Tree Term) (y n : Nat) : Decidable (Valid root p t y n) := by
  cases t with
  | atom => unfold Valid; infer_instance
  | negate x => exact validDecidable root p x n y
  | join k l r =>
    haveI := validDecidable root p l (lhsYes k r y) (lhsNo k r n)
    haveI := validDecidable root p r y n
    unfold Valid
    infer_instance

structure Reading (site : Site) where
  tree : Tree Term
  original : tree.map Prod.fst = written site.term
  yes : Nat
  no : Nat

def Atom.resolve (a : Atom String) (script : Frame.Script) : Result (Atom Nat) := do
  let pc := Capture.lookup script
  let test ← a.test?.mapM fun (at_,n) => do return (← pc at_,n)
  return ⟨← pc a.first,← pc a.last,test,a.words?⟩

def Site.read (site : Site) (script : Frame.Script) : Result (Reading site) := do
  let atoms ← site.atoms.mapM (·.resolve script)
  let some (tree,[]) := (written site.term).decorate atoms | throw "conditional operand count"
  return ⟨tree.val,tree.property,← Capture.lookup script site.yes,← Capture.lookup script site.no⟩

abbrev Reading.Correct (v : Reading site) (p : Program) :=
  ¬v.tree.Contains v.yes ∧ ¬v.tree.Contains v.no ∧ Valid v.tree p v.tree v.yes v.no

def Site.Checked (site : Site) (p : Program) :=
  ∃ v, site.read p.script = .ok v ∧ v.Correct p

def Site.check (site : Site) (p : Program) : Result (PLift (site.Checked p)) := do
  match h : site.read p.script with
  | .error e => throw e
  | .ok tree =>
    if ok : tree.Correct p then return ⟨tree,h,ok⟩
    else throw s!"the condition at {site.term.site.line} leaves its lexical operands"

def all (p : Program) : (xs : List Site) → Result (PLift (∀ x ∈ xs, x.Checked p))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let head ← x.check p
    let tail ← all p xs
    return ⟨List.forall_mem_cons.mpr ⟨head.down,tail.down⟩⟩

end Vive.Compiler.Correspondence.Framed.Condition
