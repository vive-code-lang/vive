-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Value

/-! A symbolic frame names every input position. The positions proved
vacant at entry can be used as destinations for stored variant fields. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

def EmptyAt (slots : Slots) (positions : List Nat) := ∀ i ∈ positions, slots[i]! = none

def vacancies (q : CheckedProc) :=
  if q.decl.locals.all (·.byteSource.isNone) then List.range' q.decl.args.length q.decl.locals.length else []

theorem vacancies_enter (q : CheckedProc) (width : args.size = q.decl.args.length) :
    EmptyAt (entrySlots q args) (vacancies q) := by
  unfold vacancies
  split
  · rename_i empty
    rw [entry_vacant_locals ⟨rfl,empty⟩]
    intro i inside
    have ge : args.size ≤ i := by
      obtain ⟨_,_,_⟩ := List.mem_range'.mp inside
      omega
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append_right ge]
    split <;> rfl
  · simp [EmptyAt]

def Registers.begin (size : Nat) (empty : List Nat) :=
  empty.foldl (fun regs i => regs.set! i Atom.vacant) (Registers.start size)

theorem Agrees.same (agree : Agrees env regs slots) (hit : Atom.value env a = slots[i]!) :
    Agrees env (regs.set! i a) slots := by
  have eq : slots.set! i slots[i]! = slots := by
    by_cases in_ : i < slots.size
    · rw [getElem!_pos _ i in_]
      simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, in_]
    · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, in_]
  simpa only [eq] using agree.put hit i

theorem Agrees.begin (env : Tape) (held : EmptyAt env.initial empty) :
    Agrees env (Registers.begin env.initial.size empty) env.initial := by
  have each (xs : List Nat) (vacant : EmptyAt env.initial xs) {r} (agree : Agrees env r env.initial) :
      Agrees env (xs.foldl (fun regs i => regs.set! i Atom.vacant) r) env.initial := by
    induction xs generalizing r with
    | nil => exact agree
    | cons i xs ih =>
      obtain ⟨here,rest⟩ := List.forall_mem_cons.mp vacant
      exact ih rest (agree.same here.symm)
  exact each empty held (Agrees.start env)

end Vive.Compiler.Correspondence.Marked
