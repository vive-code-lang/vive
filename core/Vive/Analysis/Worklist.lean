-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! A worklist whose visitor can transform the accumulated state, send
    further inputs, or reject the current input. The receiver of a
    successful result can recover a finite derivation in visit order. -/
namespace Vive.Analysis.Worklist

abbrev Visitor (α σ : Type) := α → List α → σ → Except String (List α × σ)

variable {α σ : Type}

/-- The three arguments of one visitor invocation. -/
structure Front (α σ : Type) where
  input : α
  rest : List α
  state : σ

/-- Each visit consumes the head and decides the next frontier.
    A rejection includes the last input in the history. -/
inductive Run (visit : Visitor α σ) : List α → σ → List (Front α σ) → Except String σ → Prop where
  | empty : Run visit [] state [] (.ok state)
  | failed (refusal : visit x xs state = .error why) : Run visit (x :: xs) state [⟨x,xs,state⟩] (.error why)
  | step (ok : visit x xs state = .ok (pending,next)) (tail : Run visit pending next visited out) :
      Run visit (x :: xs) state (⟨x,xs,state⟩ :: visited) out

private abbrev Result (claim : σ → Prop) := {out : Except String σ // ∀ s, out = .ok s → claim s}

private instance : Inhabited (Result claim) := ⟨⟨.error "",by simp⟩⟩

/-- The accumulated evidence and the history live in Prop. The recursive
    call has only the new worklist, state and visitor at runtime. -/
@[specialize] private def walk {claim : σ → Prop} (pending : List α) (state : σ) (visit : Visitor α σ)
    (keep : ∀ xs out, Run visit pending state xs (.ok out) → claim out) : Result claim :=
  match pending with
  | [] => ⟨.ok state, fun s h => by cases h; exact keep _ _ .empty⟩
  | x :: xs =>
    match h : visit x xs state with
    | .error why => ⟨.error why,by simp⟩
    | .ok (more,next) => walk more next visit fun _ _ tail => keep _ _ (.step h tail)
partial_fixpoint

/-- Execute the supplied visitor until it fails or the worklist empties. -/
def run (pending : List α) (state : σ) (visit : Visitor α σ) : Except String σ :=
  (walk (claim := fun s => ∃ xs, Run visit pending state xs (.ok s)) pending state visit
    (fun xs _ path => ⟨xs,path⟩)).val

variable {visit : Visitor α σ}

theorem ran (ok : run pending state visit = .ok result) :
    ∃ xs, Run visit pending state xs (.ok result) :=
  (walk (claim := fun s => ∃ xs, Run visit pending state xs (.ok s)) pending state visit
    (fun xs _ path => ⟨xs,path⟩)).property result ok

private theorem Run.walk (h : Run visit pending state xs result) {claim : σ → Prop}
    (keep : ∀ xs out, Run visit pending state xs (.ok out) → claim out) :
    (Worklist.walk pending state visit keep).val = result := by
  induction h with
  | empty => rw [Worklist.walk]
  | failed refusal => rw [Worklist.walk]; split <;> simp_all
  | step ok _ ih =>
    rw [Worklist.walk]
    split
    · simp_all
    · rename_i work next eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (ok.symm.trans eq))
      exact ih _

theorem Run.result (h : Run visit pending state xs out) : run pending state visit = out := h.walk _

/-- Replaying the same visitor gives the same sequence of inputs,
    intermediate states and terminal outcome. -/
theorem Run.unique (run : Run visit pending state xs out) (other : Run visit pending state ys alternative) :
    xs = ys ∧ out = alternative := by
  induction run generalizing ys alternative <;> cases other <;> simp_all
  rename_i ih _ tail
  exact ih tail

theorem accepts_iff : run pending state visit = .ok out ↔ ∃ xs, Run visit pending state xs (.ok out) :=
  ⟨ran,fun ⟨_,h⟩ => h.result⟩

end Vive.Analysis.Worklist
