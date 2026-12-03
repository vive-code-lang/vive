-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Visibility
import Vive.Compiler.Correspondence.Marked.Placement

/-! A lexical packet supplies a value for each occupied public role.
Unoccupied roles are vacant and the visible return positions use
their declaration order. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

structure Shape where
  projection : Projection
  live : Nat → Bool

def Shape.active (shape : Shape) (i : Nat) := shape.projection.contains i && shape.live i

def Shape.accepts (shape : Shape) (s : Slots) :=
  ∀ i, shape.projection.contains i → shape.live i = false → s[i]! = none

structure Packet where
  shape : Shape
  value : Nat → Atom

def packet (shape : Shape) (slots : List Binding) (default_ : Nat → Atom) : Packet :=
  ⟨shape,fun i => ((slots.find? (·.slot == i)).map (·.value)).getD (default_ i)⟩

def Packet.binding (p : Packet) (i : Nat) : Binding := ⟨i,p.value i⟩

def Packet.bindings (p : Packet) :=
  ((List.range p.shape.projection.size).filter p.shape.active).map p.binding

def Packet.visible (p : Packet) (width : Nat) (replies : List Projection) :=
  p.bindings.all fun b => Exact.visible width replies b.value

def Packet.values (p : Packet) (env : Tape) : Slots :=
  (Array.range p.shape.projection.size).map fun i => if p.shape.active i then (p.value i).value env else none

private theorem Packet.bound {p : Packet} (yes : p.shape.active i) : Packet.binding p i ∈ p.bindings := by
  have h := (Bool.and_eq_true_iff.mp yes).1
  have within := (of_decide_eq_true h).2
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr within,yes⟩,rfl⟩

theorem Packet.agrees {read : Responses} {prior future : List Exchange} (p : Packet)
    (ok : p.visible width (ranges read prior)) (match_ : Fits ⟨whole,prior ++ future⟩ p.bindings slots)
    (fits : p.shape.accepts slots) :
    p.values (initial width read whole prior) = p.shape.projection.project slots := by
  apply Array.ext (by simp [values])
  intro i h _
  have inside : i < p.shape.projection.size := by simpa [values] using h
  simp only [values,Projection.project,Array.getElem_map,Array.getElem_range]
  by_cases show_ : p.shape.projection.first ≤ i ∨ i ∈ p.shape.projection.grants
  · rw [if_pos show_]
    have seen : p.shape.projection.contains i := decide_eq_true ⟨show_,inside⟩
    cases live : p.shape.live i
    · simp [Shape.active,live,fits i seen live]
    · have active : p.shape.active i := by simp [Shape.active,seen,live]
      have member := Packet.bound active
      have known := List.all_eq_true.mp ok _ member
      rw [if_pos active]
      exact (same known).trans (match_ _ member).symm
  · simp [Shape.active,Projection.contains,show_]

structure Signature where
  width : Nat
  first : Nat
  grants : List Nat
  input : Nat → Bool
  output : Bool → Nat → Bool

def Signature.projection (sig : Signature) : Projection := ⟨sig.first,sig.width,sig.grants⟩

def Signature.entry (sig : Signature) : Shape := ⟨entire sig.width,sig.input⟩

def Signature.exit (sig : Signature) (ok : Bool) : Shape := ⟨sig.projection,sig.output ok⟩

abbrev Contracts := String → Signature

def responses (decls : Contracts) : Responses
  | .procedure name => (decls name).projection
  | .item _ => entire 2
  | _ => entire 0

def request (decls : Contracts) : Target → Shape
  | .procedure name => (decls name).entry
  | .release => ⟨entire 1,fun _ => true⟩
  | .textEq | .item _ => ⟨entire 2,fun _ => true⟩

def inputs (decls : Contracts) (target : Target) (slots : List Binding) :=
  packet (request decls target) slots (fun _ => .vacant)

def outputs (sig : Signature) (ok : Bool) (slots : List Binding) := packet (sig.exit ok) slots .input

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
