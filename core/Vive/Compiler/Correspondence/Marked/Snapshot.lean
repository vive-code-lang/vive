-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Limits
import Vive.Compiler.Correspondence.Marked.Vacant

/-!
# Facts retained across a recurrent boundary

The target may save a parameter or scalar in several places. A header
can give those places a common input when their values agree at entry
and on every backedge. It can also preserve a known literal. Together
with the preceding range guards, these facts reflect the initial
state used to validate one round.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

def Placement.get (regs : Registers) : Placement → Atom
  | .constant w => .literal w
  | .home i => regs[i]!

private theorem Placement.agree (ps : Placement) (keep : Agrees env regs slots) :
    (ps.get regs).value env = ps.atom.value ⟨slots,trace⟩ := by
  cases ps with
  | constant => rfl
  | home => exact keep.value _

structure Snapshot where
  limits : Limits := []
  shared : List (Nat × Placement) := []
  openFields : List Nat := []

def Snapshot.facts (c : Snapshot) := c.limits.facts

def Snapshot.meet (c : Snapshot) (slots : Slots) :=
  c.limits.meet slots ∧ EmptyAt slots c.openFields ∧ ∀ p ∈ c.shared, p.2.atom.value ⟨slots,[]⟩ = slots[p.1]!

theorem Snapshot.initial (slots : Slots) : Snapshot.meet {} slots := by
  simp [meet,EmptyAt,Limits.meet,Limits.facts,Holds]

def Snapshot.checked (c : Snapshot) (regs : Registers) (facts : Facts) :=
  c.limits.checked regs facts && c.openFields.all (fun i => decide (regs[i]! = .vacant)) &&
    c.shared.all (fun (i,p) => decide (p.get regs = regs[i]!))

theorem Snapshot.sound (proved : Snapshot.checked cs regs fs) (agree : Agrees env regs slots)
    (known : Holds env fs) : cs.meet slots := by
  simp only [checked,Bool.and_eq_true] at proved
  refine ⟨Limits.sound proved.1.1 agree known,?_,?_⟩
  · intro i h
    rw [←agree.value,of_decide_eq_true (List.all_eq_true.mp proved.1.2 i h)]
    rfl
  intro pair mem
  obtain ⟨i,p⟩ := pair
  have eq := of_decide_eq_true (List.all_eq_true.mp proved.2 _ mem)
  rw [← Placement.agree p agree,eq]
  exact agree.value _

def Snapshot.regs (c : Snapshot) (width : Nat) (empty : List Nat) :=
  c.shared.foldl (fun regs p => regs.set! p.1 p.2.atom) (Registers.begin width (c.openFields ++ empty))

theorem Snapshot.started (known : Snapshot.meet cs env.initial) (vacant : EmptyAt env.initial empty) :
    Agrees env (cs.regs env.initial.size empty) env.initial := by
  have all (xs : List (Nat × Placement)) (held : ∀ p ∈ xs, p.2.atom.value ⟨env.initial,[]⟩ = env.initial[p.1]!)
      {regs : Registers} (orig : Agrees env regs env.initial) :
      Agrees env (xs.foldl (fun r p => r.set! p.1 p.2.atom) regs) env.initial := by
    induction xs generalizing regs with
    | nil => exact orig
    | cons pair tail ih =>
      obtain ⟨here,rest⟩ := List.forall_mem_cons.mp held
      apply ih rest (orig.same ?_)
      obtain ⟨i,p⟩ := pair
      cases p <;> exact here
  exact all cs.shared known.2.2 (Agrees.begin env (by
    intro i h
    rcases List.mem_append.mp h with one | two
    · exact known.2.1 i one
    · exact vacant i two))

end Vive.Compiler.Correspondence.Marked
