-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Quiet
import Vive.Compiler.Correspondence.Marked.Cursor

/-!
# Strict advance at a physical loop head

A successful strict upper-bound test on the original index and an
exact increment at the backedge give strict progress in natural
numbers. The bound may be a literal or a slot.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

namespace Progress

structure Counter where
  pc : Nat
  index : Nat
  limit : Atom

def Counter.test (h : Counter) := Test.mk .lt (.input h.index) h.limit

def Counter.remaining (h : Counter) (s : Slots) : Nat :=
  match s[h.index]! with
  | some (.word n) => 2^64 - n.toNat
  | _ => 0

def Counter.advanced (h : Counter) (regs : Registers) (facts : Facts) :=
  h.test.known facts == some true && binds regs [⟨h.index,Cursor.advance (.input h.index)⟩]

private theorem original {env : Tape} (value : Atom.word? env (.input slot) = some w) :
    env.initial[slot]! = some (.word w) := by
  simp only [Atom.word?,Atom.value] at value
  split at value <;> cases value
  assumption

theorem Counter.decreases (h : Counter) (checked : h.advanced regs facts)
    (values : Agrees env regs s) (truth : Holds env facts) : h.remaining s < h.remaining env.initial := by
  simp only [advanced,Bool.and_eq_true,beq_iff_eq] at checked
  have test := Test.known_sound truth checked.1
  obtain ⟨i,a,rest⟩ := Option.bind_eq_some.mp test
  obtain ⟨n,_,order⟩ := Option.bind_eq_some.mp rest
  have before : env.initial[h.index]! = some (.word i) := original a
  have within : i < n := of_decide_eq_true (Option.some.inj order)
  obtain ⟨advanced,exact_⟩ := Cursor.advance_exact (idx := .input h.index) before within
  have after_ : s[h.index]! = some (.word (i+1)) :=
    (values.fits checked.2 _ (List.mem_cons_self ..)).trans advanced
  simp only [remaining,before,after_,exact_]
  have := UInt64.toNat_lt i
  omega

def ReturnsTo (g : Checked) (q : CheckedProc) (head : Counter) (s : Slots) :=
  ∀ t, head.remaining t < head.remaining s → Finite g q head.pc t

def Valid (g : Checked) (q : CheckedProc) (head : Counter) (pc : Nat) (regs : Registers) (facts : Facts) :=
  ∀ {env s}, Agrees env regs s → Holds env facts → ReturnsTo g q head env.initial → Finite g q pc s

theorem Valid.header {head : Counter} (read : Valid g q head head.pc (Registers.start q.decl.slots.length) [])
    (s : Slots) : Finite g q head.pc s := by
  by_cases size : s.size = q.decl.slots.length
  · have align := Agrees.start (Tape.mk s [])
    simp only [size] at align
    apply read align (by simp [Holds])
    intro t lt
    exact read.header t
  · exact Finite.wrongSize size
termination_by head.remaining s

theorem Valid.again {head : Counter} (seen : head.advanced regs facts) : Valid g q head head.pc regs facts :=
  fun values facts more => more _ (head.decreases seen values facts)

theorem Valid.settled (ok : Settled g q pc) : Valid g q h pc regs facts := fun _ _ _ => ok _

end Progress

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
