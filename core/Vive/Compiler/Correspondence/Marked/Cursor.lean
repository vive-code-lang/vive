-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Protocol

/-! The cursor of a counted scope starts at zero. Every completed
iteration advances by one while retaining the captured endpoint. The
number of indices left decreases even if a particular branch makes
no direct calls. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

structure Cursor where
  index : Nat
  endpoint : Nat

def Cursor.remaining (c : Cursor) (slots : Slots) : Nat :=
  match slots[c.index]!, slots[c.endpoint]! with
  | some (.word i), some (.word n) => n.toNat - i.toNat
  | _, _ => 0

def Cursor.Advances (c : Cursor) (old next : Slots) :=
  ∃ i n j, old[c.index]! = some (.word i) ∧ old[c.endpoint]! = some (.word n) ∧ i < n ∧
    next[c.index]! = some (.word j) ∧ next[c.endpoint]! = some (.word n) ∧ j.toNat = i.toNat + 1

theorem Cursor.Advances.decreases (next : Cursor.Advances c before after) :
    c.remaining after + 1 = c.remaining before := by
  obtain ⟨i,n,j,a,b,within,d,e,f⟩ := next
  simp only [remaining,a,b,d,e]
  change (n.toNat - j.toNat) + 1 = n.toNat - i.toNat
  rw [f]
  have := UInt64.lt_iff_toNat_lt.mp within
  omega

def Cursor.Transfer (c : Cursor) (initial : Bool) (before after : Slots) :=
  if initial then after[c.index]! = some (.word 0) else c.Advances before after

def Cursor.advance (index : Atom) := Atom.apply .add index (.literal 1)

theorem Cursor.advance_exact (value : Atom.value env idx = some (.word a)) (within : a < stop) :
    Atom.value env (advance idx) = some (.word (a+1)) ∧ (a+1).toNat = a.toNat+1 := by
  refine ⟨Atom.binary_value value rfl, ?_⟩
  have := UInt64.lt_iff_toNat_lt.mp within
  have := UInt64.toNat_lt stop
  rw [UInt64.toNat_add]
  change (a.toNat+1) % 2^64 = a.toNat+1
  omega

def Cursor.test (c : Cursor) := Test.mk .lt (.input c.index) (.input c.endpoint)

def Cursor.tested (c : Cursor) (initial : Bool) (regs : Registers) (facts : Facts) :=
  if initial then binds regs [⟨c.index,.literal 0⟩] else
    c.test.known facts == some true &&
    binds regs [⟨c.index,advance (.input c.index)⟩,⟨c.endpoint,.input c.endpoint⟩]

private theorem input {env : Tape} (read : Atom.word? env (.input slot) = some w) :
    env.initial[slot]! = some (.word w) := by
  simp only [Atom.word?, Atom.value] at read
  split at read <;> cases read
  assumption

private theorem Cursor.inside (test : (Cursor.test c).value env = some true) :
    ∃ i n, env.initial[c.index]! = some (.word i) ∧ env.initial[c.endpoint]! = some (.word n) ∧ i < n := by
  obtain ⟨i,a,rest⟩ := Option.bind_eq_some.mp test
  obtain ⟨n,b,ord⟩ := Option.bind_eq_some.mp rest
  exact ⟨i,n,input a,input b,of_decide_eq_true (Option.some.inj ord)⟩

theorem Cursor.transfer (c : Cursor) (ok : c.tested initial regs facts)
    (known : Holds env facts) (agree : Agrees env regs slots) : c.Transfer initial env.initial slots := by
  cases initial with
  | true => exact agree.fits ok _ (List.mem_cons_self ..)
  | false =>
    simp only [tested,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨i,n,idx,end_,bound⟩ := Cursor.inside (Test.known_sound known ok.1)
    have actual := agree.fits ok.2
    simp only [Fits,List.forall_mem_cons] at actual
    obtain ⟨next,sum⟩ := Cursor.advance_exact (idx := .input c.index) idx bound
    exact ⟨i,n,i+1,idx,end_,bound,actual.1.trans next,actual.2.1.trans end_,sum⟩

end Vive.Compiler.Correspondence.Marked
