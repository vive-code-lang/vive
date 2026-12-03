-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Placements
import Vive.Core.ReferenceFacts

/-! Word assignments in a finite membership test. A functional
    update of the operand environment agrees with the physical
    update in a successful Reference action. -/
namespace Vive.Compiler.Correspondence.Framed.Collection
open Core Reference
open Frame.Order (Performs)

abbrev Inputs := Arg → Result UInt64

def Inputs.store (old : Inputs) (slot : Nat) (v : UInt64) (operand : Arg) :=
  if operand = .reg slot then .ok v else old operand

theorem Inputs.placed {s : Slots} (h : dst < s.size) (value : UInt64) :
    readArg (s.set! dst (some (.word value))) = Inputs.store (readArg s) dst value := by
  funext operand
  unfold store
  split
  · subst operand
    rw [readArg,liveAt_set_self h]
    rfl
  · exact readArg_set_word_other operand (by assumption) s value

def Stable (p : Frame.Order.Program) (q : CheckedProc) : Arg → Prop
  | .lit _ => True
  | .reg n => ∀ ins ∈ q.code.toList, Frame.Order.Keeps p (.current n) ins

instance : Decidable (Stable p q a) := by cases a <;> unfold Stable <;> infer_instance

theorem Stable.extra (st : Stable p q a) (allow : Frame.Order.emitted p q i op = true)
    (ran : Performs p.graph d policy s op event ok t) : readArg t a = readArg s a := by
  cases a with
  | lit _ => rfl
  | reg n =>
    obtain ⟨pass,_,_,hit⟩ := Frame.Order.emitted_iff.mp allow
    have same := Frame.Lifetime.unchanged (key := .reg n) ran (st _ hit (Bool.and_eq_true_iff.mp pass).1)
    change liveAt t n = liveAt s n at same
    simp only [readArg,same]

def Inputs.Same (p : Frame.Order.Program) (q : CheckedProc) (a b : Inputs) :=
  ∀ key, Stable p q key → a key = b key

theorem Inputs.Same.store (same : Inputs.Same p q a b) :
    Inputs.Same p q (Inputs.store a dst x) (Inputs.store b dst x) := by
  intro k h
  simp only [Inputs.store,same k h]

inductive Compute where
  | constant (value : UInt64)
  | binary (fn : IR.Bin) (left right : Arg)

namespace Compute

def operation (dst : Nat) : Compute → Op
  | .constant k => .set dst (.lit k)
  | .binary op a b => .bin op dst a b

def run (read_ : Inputs) : Compute → Result UInt64
  | .constant k => .ok k
  | .binary op a b => do return op.eval (← read_ a) (← read_ b)

def Protected (p : Frame.Order.Program) (q : CheckedProc) : Compute → Prop
  | .constant _ => True
  | .binary _ a b => Stable p q a ∧ Stable p q b

instance : Decidable (Protected p q f) := by cases f <;> unfold Protected <;> infer_instance

theorem equivalent {f : Compute} (h : f.Protected p q) (eq : Inputs.Same p q a b) : f.run a = f.run b := by
  cases f with
  | constant => rfl
  | binary op x y => simp only [run,eq x h.1,eq y h.2]

theorem step {f : Compute} (inside : dst < s.size) (did : Performs g d policy s (f.operation dst) e ok t) :
    ∃ val, f.run (readArg s) = .ok val ∧ ok = true ∧ readArg t = Inputs.store (readArg s) dst val := by
  cases f with
  | constant k =>
    cases did with
    | denied no => cases no
    | scheduled run => cases run
    | primitive h => cases h; exact ⟨_,rfl,rfl,Inputs.placed inside _⟩
  | binary op x y =>
    cases did with
    | denied no => cases no
    | scheduled run => cases run
    | primitive h =>
      obtain ⟨l,left,h⟩ := Result.bind_ok h
      obtain ⟨r,right,done⟩ := Result.bind_ok h
      cases done
      exact ⟨_,by simp only [run,left,right]; rfl,rfl,Inputs.placed inside _⟩

end Compute
end Vive.Compiler.Correspondence.Framed.Collection
