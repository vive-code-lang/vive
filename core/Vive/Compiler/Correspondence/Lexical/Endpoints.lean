-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Layout
import Vive.Compiler.Correspondence.Lexical.Block

/-! A continuation identifies the target instruction and the lexical
    variables that must still have their values there. Leaving a scope
    removes its local binding before checking the destination. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

structure Position where
  pc : Nat
  layout : Layout

inductive Endpoint (α := UInt64) where
  | impossible
  | active (pos : Position) (vars : Scope α)
  | answer (w : Option α)

structure Destination where
  position : Option Position := none
  removed : Nat := 0

def Destination.of (p : Position) : Destination := ⟨some p,0⟩

def Destination.nested (d : Destination) := {d with removed := d.removed+1}

def Destination.accept (d : Destination) (vars : Scope α) : Endpoint α :=
  match d.position with
  | none => .impossible
  | some p => .active p (vars.drop d.removed)

@[simp] theorem Destination.of_accept (p : Position) (vars : Scope α) :
    (of p).accept vars = .active p vars := by simp [accept,of]

@[simp] theorem Destination.nested_accept (d : Destination) (vars : Scope α) :
    d.nested.accept vars = d.accept vars.tail := by
  cases vars <;> simp [accept,nested]

structure Edges where
  next : Destination := {}
  leave : Destination := {}
  again : Destination := {}

def Edges.escape (d : Edges) : Signal α → Endpoint α
  | .leave xs => d.leave.accept xs
  | .again xs => d.again.accept xs
  | .answer v => .answer v

def Edges.resolve (d : Edges) : Flow α → Endpoint α := Sum.elim d.next.accept d.escape

def Edges.choose (d : Edges) (yes no : Destination) : Choice α → Endpoint α :=
  Sum.elim (Sum.elim yes.accept no.accept) d.escape

def Edges.nested (d : Edges) := Edges.mk d.next.nested d.leave.nested d.again.nested

theorem Edges.pop (d : Edges) (out : Flow) : d.nested.resolve out = d.resolve (Flow.pop out) := by
  rcases out with vars | (l|r|w) <;> simp [Flow.pop,nested,resolve,escape]

def Endpoint.eval (v : Inputs) : Endpoint Term → Endpoint
  | .impossible => .impossible
  | .active p vars => .active p (vars.eval v)
  | .answer w => .answer (w.map (Term.eval v))

@[simp] theorem Destination.eval (d : Destination) (xs : Scope Term) :
    (d.accept xs).eval v = d.accept (xs.eval v) := by
  unfold accept
  cases d.position <;> simp [Endpoint.eval, Scope.eval, Scope.mapValues]

structure Worker where
  proc : CheckedProc
  output : Nat

def Endpoint.holds (w : Worker) (here : Site) (slots : Slots) : Endpoint → Prop
  | .impossible => False
  | .active pos vars => here = .here pos.pc ∧ slots.size = w.proc.decl.slots.length ∧
    slots[w.output]? = some none ∧ Located slots pos.layout vars
  | .answer value => here = .stop value.isSome ∧ slots[w.output]? = some (value.map Value.word)

private def vacancy (n : Node) (dst : Nat) :
    Result (PLift (∀ {v slots width}, n.state.Valid v slots width → slots[dst]? = some none)) :=
  match h : n.state.bank dst with
  | .vacant => .ok ⟨fun hv => by have := hv.bank dst; simpa [h,Cell.holds] using this⟩
  | _ => .error "result slot must be vacant"

def Endpoint.check (w : Worker) (n : Node) (at_ : Endpoint Term) :
    Result (PLift (∀ {v slots}, n.state.Valid v slots w.proc.decl.slots.length →
      (at_.eval v).holds w n.site slots)) := do
  match at_ with
  | .impossible => throw "unreachable continuation"
  | .active pos vars =>
    if hit : n.site = .here pos.pc then
      let vac ← vacancy n w.output
      let valid ← n.state.locate pos.layout vars
      return ⟨fun hv => ⟨hit,hv.size,vac.down hv,valid.down hv⟩⟩
    throw s!"expected continuation {pos.pc}"
  | .answer none =>
    if hit : n.site = .stop false then
      let vac ← vacancy n w.output
      return ⟨fun hv => ⟨hit,vac.down hv⟩⟩
    throw "expected refusal"
  | .answer (some t) =>
    if hit : n.site = .stop true then
      let ⟨actual,read⟩ ← n.state.bank.operand (.reg w.output)
      let same ← n.state.same actual t
      return ⟨fun {v} _ hv => ⟨hit,by
        have := Bank.value hv.bank read
        simpa only [same.down v hv.facts,Option.map_some] using this⟩⟩
    throw "expected successful publication"

end Vive.Compiler.Correspondence.Lexical
