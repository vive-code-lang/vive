-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Vacancies
import Vive.Compiler.Correspondence.Lexical.Block

/-! A continuation identifies the target instruction and the lexical
    variables that must still have their values there. Leaving a scope
    removes its local binding before checking the destination. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

structure Position where
  pc : Nat
  layout : Layout

inductive Endpoint (α := Packet) where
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

def Endpoint.eval (v : Inputs) : Endpoint Terms → Endpoint
  | .impossible => .impossible
  | .active p vars => .active p (vars.eval v)
  | .answer w => .answer (w.map (Terms.eval v))

@[simp] theorem Destination.eval (d : Destination) (xs : Scope Terms) :
    (d.accept xs).eval v = d.accept (xs.eval v) := by
  unfold accept
  cases d.position <;> simp [Endpoint.eval, Scope.eval, Scope.mapValues]

def Position.fresh (p : Position) (w : Worker) :=
  if w.proc.code[p.pc]? matches some .fault then [] else
  w.outputs.filter fun i => !p.layout.any (·.2.places.contains (.reg i))

theorem Position.vacant {w : Worker} (ok : Lexical.vacant s w.outputs) (p : Position) : Lexical.vacant s (p.fresh w) := by
  unfold fresh; split
  · intro i h; cases h
  · exact fun i h => ok i (List.mem_filter.mp h).1

def Endpoint.holds (w : Worker) (here : Site) (slots : Slots) : Endpoint → Prop
  | .impossible => False
  | .active pos vars => here = .here pos.pc ∧ slots.size = w.proc.decl.slots.length ∧
    vacant slots (pos.fresh w) ∧ vacant slots (w.vacancies pos.pc) ∧ Located slots pos.layout vars
  | .answer value => here = .stop (w.encoding.flag value) ∧ w.encoding.present w.output w.result value slots

private theorem read_outputs (h : represents slots ((List.range' i width).map IR.Arg.reg) ws) :
    emitted i width (some ws) slots := by
  induction width generalizing i ws with
  | zero => cases ws <;> simp_all [represents,emitted]
  | succ k ih =>
    rw [List.range'_succ,List.map_cons] at h
    cases ws with
    | nil => cases h
    | cons x xs =>
      obtain ⟨head,tail⟩ := h
      obtain ⟨len,read⟩ := ih tail
      refine ⟨by simp [len xs rfl],?_⟩
      rintro (_|j) bound
      · exact head
      · simpa [Nat.add_assoc,Nat.add_comm 1 j] using read j (by omega)

private def finish (format : Encoding) (base : Nat) (result : Shape) (n : Node) (ts : Option Terms) :
    Result (PLift (∀ {v slots width}, n.state.Valid v slots width →
      let value := ts.map (Terms.eval v)
      n.site = .stop (format.flag value) ∧ format.present base result value slots)) := do
  match format,ts with
  | .packet,none =>
    if hit : n.site = .stop false then
      let vac ← checkVacant n.state (List.range' base result.width)
      return ⟨fun hv => ⟨hit,vacant.published (vac.down hv)⟩⟩
    throw "expected refusal"
  | .packet,some t =>
    if hit : n.site = .stop true then
      let match_ ← n.state.matchPlaces ((List.range' base result.width).map IR.Arg.reg) t
      let inside ← n.state.inside t result
      return ⟨fun {v} _ _ hv => ⟨hit,read_outputs (match_.down hv),by simpa using inside.down v hv.facts⟩⟩
    throw "expected successful publication"
  | .split _,none => throw "expected one of the projected exits"
  | .split f,some t =>
    match hit : n.site with
    | .stop ok =>
      let copied ← n.state.matchPlaces (f.places ok base) t
      let holes ← checkVacant n.state (f.missing ok base)
      let inside ← n.state.inside t result
      if tags : f.yes.tag ≠ f.no.tag then
        return ⟨fun {v} _ _ hv => by
          have flag : (Encoding.split f).flag (some (t.eval v)) = ok := Split.status tags (copied.down hv)
          refine ⟨?_,⟨rfl,t.eval v,rfl,?_⟩,by simpa using inside.down v hv.facts⟩
          · simp [flag]
          · change f.projects ((Encoding.split f).flag (some (t.eval v))) base _ _
            rw [flag]; exact ⟨copied.down hv,holes.down hv⟩⟩
      throw "expected distinct exit tags"
    | _ => throw "expected a projected result"

def Endpoint.check (w : Worker) (n : Node) (at_ : Endpoint Terms) :
    Result (PLift (∀ {v slots}, n.state.Valid v slots w.proc.decl.slots.length →
      (at_.eval v).holds w n.site slots)) := do
  match at_ with
  | .impossible => throw "unreachable continuation"
  | .active pos vars =>
    if hit : n.site = .here pos.pc then
      let vac ← checkVacant n.state (pos.fresh w)
      let holes ← checkVacant n.state (w.vacancies pos.pc)
      let valid ← n.state.locate pos.layout vars
      return ⟨fun hv => ⟨hit,hv.size,vac.down hv,holes.down hv,valid.down hv⟩⟩
    throw s!"expected continuation {pos.pc}"
  | .answer v =>
    let ok ← finish w.encoding w.output w.result n v
    return ⟨fun h => ok.down h⟩

end Vive.Compiler.Correspondence.Lexical
