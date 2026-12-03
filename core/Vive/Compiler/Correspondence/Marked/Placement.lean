-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Bounds

/-! A lexical value may be carried in a physical slot or retained as a
literal. Both representations preserve its exact value across the loop
boundary. Placements proposed from symbolic registers are witnesses
checked at entry and at every backedge. -/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

structure Binding where
  slot : Nat
  value : Atom
  deriving Repr, DecidableEq

def Fits (env : Tape) (expected : List Binding) (slots : Slots) :=
  ∀ b ∈ expected, slots[b.slot]! = b.value.value env

def binds (regs : Registers) (expected : List Binding) : Bool :=
  expected.all fun b => decide (regs[b.slot]? = some b.value)

theorem Agrees.fits (h : Agrees env regs slots) (valid : binds regs bs) : Fits env bs slots := by
  intro b member
  have hit := of_decide_eq_true (List.all_eq_true.mp valid b member)
  rw [← h.value]
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hit]

structure SavedInputs where
  values : List Atom
  moving : List Bool

/-- A placement refers only to the frame at the beginning of a phase. -/
inductive Placement where
  | home (slot : Nat)
  | constant (v : UInt64)
  deriving Repr, DecidableEq

def Placement.atom : Placement → Atom
  | .home slot => .input slot
  | .constant v => .literal v

/-- Each home must contain the current lexical value. A constant
requires a literal of that same value at the handoff. -/
def pin : List Placement → List Atom → Option (List Binding)
  | [], [] => some []
  | .home slot :: ps, v :: vs => (pin ps vs).map (⟨slot,v⟩ :: ·)
  | .constant w :: ps, v :: vs => if v = .literal w then pin ps vs else none
  | _, _ => none

def Saved (env : Tape) (xs : List Atom) (map : List Placement) (slots : Slots) :=
  ∃ values, pin map xs = some values ∧ Fits env values slots

theorem Saved.tail (valid : Saved env (x :: xs) (p :: ps) slots) : Saved env xs ps slots := by
  obtain ⟨bs,pinned,fit⟩ := valid
  cases p with
  | home i =>
    simp only [pin,Option.map_eq_some'] at pinned
    obtain ⟨rest,hit,rfl⟩ := pinned
    exact ⟨_,hit,fun _ h => fit _ (List.mem_cons_of_mem _ h)⟩
  | constant w =>
    simp only [pin] at pinned
    split at pinned <;> first | exact ⟨_,pinned,fit⟩ | contradiction

/-- Every lexical value at the end of one phase is exactly its value
at the start of the next. The equation includes all instances of
a value that carries through multiple lexical bindings. -/
theorem Saved.recovered (proof : Saved env xs map slots) (tail : List Exchange) :
    (map.map (fun p => p.atom.value ⟨slots,tail⟩)) = xs.map (·.value env) := by
  obtain ⟨bs,pinned,fit⟩ := proof
  induction map generalizing xs bs with
  | nil => cases xs <;> simp_all [pin]
  | cons pos ps ih =>
    cases xs with
    | nil => cases pos <;> contradiction
    | cons v vs =>
      cases pos with
      | home i =>
        simp only [pin,Option.map_eq_some'] at pinned
        obtain ⟨rest,hit,rfl⟩ := pinned
        have first := fit _ (List.mem_cons_self ..)
        have next := ih rest hit (fun b h => fit b (List.mem_cons_of_mem _ h))
        exact List.cons.injEq .. |>.mpr ⟨first,next⟩
      | constant w =>
        simp only [pin] at pinned
        split at pinned
        · rename_i eq
          cases eq
          exact congrArg (List.cons (some (Value.word w))) (ih bs pinned fit)
        · contradiction

end Vive.Compiler.Correspondence.Marked
