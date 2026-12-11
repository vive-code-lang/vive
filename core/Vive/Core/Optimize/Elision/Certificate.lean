-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Address
import Vive.Core.Optimize.Elision.Rule
import Std.Data.TreeMap.Basic

/-! Check a table of inequalities against every incoming edge of a scope. -/
namespace Vive.Core.Optimizer.Elision

abbrev Row := List Form

def Row.entails (row : Row) (g : Form) :=
  g.obvious || row.any (fun f => f.offset ≤ g.offset && f.terms == g.terms)

structure Edge where
  writes : Option (List Nat)
  delayed : Thunk (List Rule)

@[inline] def Edge.rules (e : Edge) := e.delayed.get

@[simp] theorem Edge.rules_mk (writes : Option (List Nat)) (f : Unit → List Rule) :
    (Edge.mk writes (Thunk.mk f)).rules = f () := rfl

def Edge.ofOp (len : Nat) (inputs : Frames) (op : Op) (ok : Bool) : Edge :=
  ⟨Elision.writes inputs op ok,Thunk.mk fun _ => Rule.instruction len op ok⟩

def edges (len : Nat) (inputs : Frames) : Instr → List (Nat × Edge)
  | .jump dst => [(dst,⟨some [],Thunk.mk fun _ => []⟩)]
  | .step op yes no => [(yes,.ofOp len inputs op true),(no,.ofOp len inputs op false)]
  | _ => []

def Edge.alternatives (e : Edge) (g : Form) (hints : List Nat) : List Row :=
  match e.writes with
  | none => []
  | some slots =>
    let reduced := e.rules.flatMap fun r => (r.factors g hints).filterMap (r.reduce g slots)
    if g.untouched slots then reduced ++ [[g]] else reduced

abbrev Rows := Std.TreeMap Nat Row
abbrev Hints := Std.HashMap Nat (List Nat)

/-- Unguarded workers start at PC zero. A guarded copy starts after its
    gate and can use those premises only inside that copy. -/
structure Scope where
  start : Nat := 0
  entry : Row := []
  member : Nat → Bool := fun _ => true

/-- With no terms to cancel or hinted factors, a constant travels
    unchanged to entry. Subtracting descriptor lower bounds cannot
    cancel a negative extent coefficient. -/
@[inline] def Scope.excludes (scope : Scope) (hints : Hints) (g : Form) :=
  scope.entry.isEmpty && (if g.terms.isEmpty then hints.isEmpty && g.offset < 0
    else g.terms.any Terms.negativeSize)

/-- Validate all predecessor obligations using only checked frame code.
    A cyclic argument is legitimate only if every entering edge establishes
    it and every backedge preserves it. -/
def closed (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints) (rows : Rows) :=
  let len := p.decl.slots.length
  (rows.getD scope.start []).all scope.entry.entails &&
    (List.range p.code.size).all fun pc => !scope.member pc ||
      (edges len inputs p.code[pc]!).all fun (dst,e) => !scope.member dst ||
        (rows.getD dst []).all fun g => (e.alternatives g (hints.getD pc [])).any fun needs =>
          needs.all (rows.getD pc []).entails

structure Certificate (p : CheckedProc) (inputs : Frames) (scope : Scope) where
  rows : Rows
  checked : ∃ hints, closed p inputs scope hints rows

def Certificate.admits (proof : Certificate p inputs scope) (pc : Nat) (a : Access) :=
  (proof.rows.getD pc []).entails (.fits a)

def verify (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints)
    (rows : Rows) : Option (Certificate p inputs scope) :=
  if rows.isEmpty then some ⟨{},hints,by simp [closed]⟩
  else if ok : closed p inputs scope hints rows then some ⟨rows,hints,ok⟩ else none

/-- Only an inspected worker retains the rows behind its approved PCs. -/
structure Sites (p : CheckedProc) (frames : Frames) (scope : Scope := {}) where
  pcs : Std.HashSet Nat := {}
  observed : Rows := {}
  checked : ∀ pc a, pcs.contains pc = true → p.code[pc]?.bind Access.atInstr = some a →
    ∃ c : Certificate p frames scope, c.admits pc a := by simp

/-- Facts established on every external edge to a loop can differ from
    the values at its backedges. The supporting table still closes on
    the entire graph, so earlier exits and later re-entry are covered. -/
def external (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) (rows : Rows) :=
  let len := p.decl.slots.length
  (head != 0 || facts.all Form.obvious) &&
    (List.range p.code.size).all fun pc => inside.contains pc ||
      (edges len .opaque p.code[pc]!).all fun (dst,e) => dst != head ||
        facts.all fun g => (e.alternatives g []).any fun needs => needs.all (rows.getD pc []).entails

def AtEntry (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) : Prop :=
  facts.all Form.obvious ∨ ∃ c : Certificate p .opaque {}, external p head inside facts c.rows

end Vive.Core.Optimizer.Elision
