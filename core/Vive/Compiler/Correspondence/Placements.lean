-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Continuations
import Vive.Compiler.Correspondence.Lifetimes

/-! A value can have a different physical location at each point
    between the return of a call and publication of its results.
    Track all of those locations forward from that particular reply. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

abbrev Places (width : Nat) (op : Op) (src dst : Nat) :=
  (src = dst ∧ Lifetime.stable op (.reg src) = true) ∨ (dst < width ∧ Lifetime.Copy op (.reg src) (.reg dst))

theorem Places.value (ok : Places width op src dst) (effect : Performs g d policy s op e status t)
    (bound : s.size = width) : liveAt t dst = liveAt s src := by
  rcases ok with ⟨rfl,keep⟩ | ⟨inside,copy⟩
  · exact Lifetime.unchanged effect keep
  · exact Lifetime.copied effect copy (by simpa [Lifetime.bounded,bound] using inside)

def Sends (width : Nat) (g : Checked) (loc : Nat → Nat) (i : Nat) : Option Instr → Prop
  | some (.jump j) => loc i = loc j
  | some (.step op y n) => Places width op (loc i) (loc y) ∧
      (Alignment.refusal g g op = true → Places width op (loc i) (loc n))
  | _ => False

instance : Decidable (Sends width g loc i ins) := by
  cases ins with
  | none => unfold Sends; infer_instance
  | some op => cases op <;> unfold Sends <;> infer_instance

def Keeps (p : Program) (slot : Nat) : Instr → Prop
  | .step op .. => transfer p.script op = true → Lifetime.stable op (.reg slot) = true
  | _ => True

instance : Decidable (Keeps p slot ins) := by cases ins <;> unfold Keeps <;> infer_instance

abbrev Holds (p : Program) (q : CheckedProc) (first last : Nat) (loc : Nat → Nat) :=
  ∀ i ∈ List.range' first (last-first),
    Sends q.decl.slots.length p.graph loc i (p.read i) ∧ ∀ ins ∈ q.code.toList, Keeps p (loc i) ins

theorem Holds.carried (h : Holds p q first last loc) :
    Carried p q policy first last (fun i slots => liveAt slots (loc i)) := by
  intro i a j b lo hi width edge
  obtain ⟨sent,extra⟩ := h i (List.mem_range'.mpr ⟨i-first,by omega,by omega⟩)
  cases edge with
  | jump hit =>
    simp only [hit,Sends] at sent
    exact congrArg (liveAt a) sent.symm
  | @act _ _ _ _ _ ok _ hit ran =>
    simp only [hit,Sends] at sent
    cases ok with
    | false => exact (sent.2 (ran.enabled rfl)).value ran width
    | true => exact sent.1.value ran width
  | insert permitted ran =>
    obtain ⟨pass,_,_,hit⟩ := emitted_iff.mp permitted
    exact Lifetime.unchanged ran (extra _ hit (Bool.and_eq_true_iff.mp pass).1)

end Vive.Compiler.Correspondence.Frame.Order
