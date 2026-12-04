-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Enclosed
import Vive.Core.Reference.SlotTransfer

/-!
# Relaying a smaller receiver through a supplier call

The child receives the first argument of the call in its
first formal slot. If the argument occurs once, the caller
gets the corresponding returned value at the same position.
A reduction proved under the child’s exact arity therefore
applies to an ordinary return from the forwarding wrapper.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

variable {g : Checked} {q : CheckedProc} {w : Weight}

theorem Answered.leaves (response : Answered g name args bit out) (local_ : q.decl.nativeLeaf = none)
    (lookup : Machine.findProc g name = .ok q) : Leaves g q bit out 0 (entrySlots q args) := by
  cases response with
  | native found leaf => cases Except.ok.inj (found.symm.trans lookup); rw [local_] at leaf; contradiction
  | worker found _ run => cases Except.ok.inj (found.symm.trans lookup); exact Termination.leaves run

def Transfers (g : Checked) (w : Weight) (name : String) (arity : Nat) :=
  ∀ args out, args.size = arity → Answered g name args true out → w out[0]! < w args[0]!

abbrev Child (g : Checked) (w : Weight) := (name : String) → (arity : Nat) → Option (PLift (Transfers g w name arity))

def child (trace : Traces g w) : Child g (enclosed w) := fun name arity => do
  match lookup : Machine.findProc g name with
  | .error _ => none
  | .ok q =>
    if local_ : q.decl.nativeLeaf.isNone then
      let ⟨proof⟩ ← boxed? trace q 0 arity
      return ⟨fun _ _ size response => proof _ _ size (response.leaves (Option.isNone_iff_eq_none.mp local_) lookup)⟩
    none

private theorem firstActual (s : Slots) (i : Nat) (tail : List Nat) : (SlotTransfer.actuals s (i::tail))[0]! = s[i]! := by
  simp [SlotTransfer.actuals]

private theorem firstReply {s out : Slots} (bound : i < s.size) (last : i ∉ tail) :
    (restoreArgs (moveArgs s (i :: tail)) (i :: tail) out)[i]! = out[0]! := by
  have got := Range.restore_last_actual (moveArgs s (i::tail)) out [] tail i (by simpa [moveArgs_size] using bound) last
  simp only [List.nil_append,List.length_nil] at got
  rw [getElem!_def,got]

theorem Turn.forwarded (turn : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (.call name ts (i::tail) []) y n))
    (once : i ∉ tail) (absent : w none = 0) (less : Transfers g w name (i::tail).length) :
    (dst = y ∧ w t[i]! < w s[i]!) ∨ dst = n := by
  cases turn with
  | jump hit => rw [site] at hit; cases hit
  | op hit ran => cases Option.some.inj (hit.symm.trans site); cases ran
  | refused hit _ => cases Option.some.inj (hit.symm.trans site); exact .inr rfl
  | reply hit pre response =>
    cases Option.some.inj (hit.symm.trans site)
    rw [SlotTransfer.prepare] at pre
    cases pre
    rename_i out bit
    cases bit with
    | false => exact .inr rfl
    | true =>
      have h := less _ _ (SlotTransfer.actuals_size ..) response
      rw [firstActual] at h
      have bound : i < s.size := by
        by_cases fit : i < s.size
        · exact fit
        have missing : s[i]! = none := getElem!_neg s i fit
        rw [missing,absent] at h
        omega
      left
      exact ⟨rfl,by simpa [firstReply bound once,restoreParents] using h⟩

def Effects.sent (next : Child g w) (absent : w none = 0) (q : CheckedProc) (slot pc : Nat) :
    Option (Effects g q (usingSlot w slot) pc) := do
  match site : (q.code[pc]? : Option Instr) with
  | some (.step (.call name _ (i::args) []) y n) =>
    if use : i = slot ∧ slot ∉ args then
      let ⟨inner⟩ ← next name (i::args).length
      return ⟨[(y,.less),(n,.unknown)],by
        intro _ _ _ step
        cases use.1
        rcases step.forwarded site use.2 absent inner with ⟨rfl,lt⟩ | rfl
        · exact ⟨.less,by simp,lt⟩
        · exact ⟨.unknown,by simp,True.intro⟩⟩
    none
  | _ => none

def forward? (next : Child g w) (absent : w none = 0) (q : CheckedProc) (slot : Nat) :
    Option (PLift (Reduces g w q slot)) := do
  let step := Effects.sent next absent q slot
  guard ((List.range q.code.size).any (fun i => (step i).isSome))
  reduced q w slot (fun i => (step i).getD (.default_ _ slot q i))

def deque? (g : Checked) (q : CheckedProc) : Option ((i : Nat) × PLift (Reduces g (enclosed mass) q i)) := do
  return ⟨0, ← forward? (child extract) rfl q 0⟩

end ViveProofs.Ownership.Termination
