-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve
import ViveProofs.CoreSyntax.Decode.Edge

/-! The address space used by the production line decoder. The size
    supplied to fallthrough excludes the synthesized refusal return. -/
namespace ViveProofs.CoreSyntax.Decode
open Vive.Core
open Check (Continuation resolveLine)

abbrev Labels := Std.HashMap String Nat

def Label (labels : Labels) (name : String) (dest : Nat) := labels[name]? = some dest

def Next (size pc dest : Nat) := dest = pc+1 ∧ dest < size

def Connected (labels : Labels) (size pc : Nat) (op : Op) (edge : Continuation) (ins : Instr) :=
  ∃ yes no, Edge (Label labels) (Next size pc) op edge yes no ∧ ins = .step op yes no

theorem lookup_iff {entry : Option Nat} :
    (match entry with | some i => .ok i | none => .error err : Result Nat) = .ok dest ↔ entry = some dest := by
  cases entry <;> simp

private theorem fallthrough (err : String) :
    (if pc+1 < size then pure (pc+1) else throw err : Result Nat) = .ok dest ↔ Next size pc dest := by
  unfold Next
  by_cases e : dest = pc+1
  · subst dest; split <;> simp_all [pure,Except.pure,throw]
  · split <;> simp [pure,Except.pure,throw,e,Ne.symm e]

theorem prepared_iff : resolveLine p scope labels size pc ln (some (op,edge)) = .ok ins ↔
    Connected labels size pc op edge ins := by
  have connect (f : String → Nat → Prop) (h : ∀ n dest, f n dest ↔ Label labels n dest) :
      (∃ yes no, Edge f (Next size pc) op edge yes no ∧ ins = .step op yes no) ↔
        Connected labels size pc op edge ins := by
    have same : f = Label labels := funext fun n => funext fun i => propext (h n i)
    rw [same]; rfl
  simp only [resolveLine,bind_pure,edge_iff,fallthrough]
  apply connect
  intro n dest
  exact lookup_iff

end ViveProofs.CoreSyntax.Decode
