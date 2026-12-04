-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Source

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open SmallStep (Activation Code Dispatch Tick Path Finite start dispatch)
open Borrowed (Actuals)

/-- Replace the decision state throughout a lexical prefix.
    Other state components, including provider state, follow
    the original command path. -/
def Replayed (f : Offer σ) (g : Offer τ) (get : α → σ) (put : α → τ → β) (a b : α)
    (run_ : β → β → Prop) :=
  ∃ log, Reads f (get a) log (get b) ∧ ∀ x z, Reads g x log z → run_ (put a x) (put b z)

def Replaces (lhs : Dispatch ι α) (rhs : Dispatch ι β) (get : α → σ) (put : α → τ → β) (f : Offer σ) (g : Offer τ) :=
  ∀ site req args a c b, lhs site req args a c b → Replayed f g get put a b (fun x z => rhs site req args x c z)

variable {lhs : Dispatch ι α} {rhs : Dispatch ι β} {get : α → σ} {put : α → τ → β} {f : Offer σ} {g : Offer τ}
  (pair : Replaces lhs rhs get put f g)
include pair

private theorem single (h : Tick lhs current a next_ b) :
    Replayed f g get put a b (fun x z => Tick rhs current x next_ z) := by
  induction h with
  | loop => exact ⟨[],rfl,fun _ _ eq => by cases eq; exact .loop⟩
  | resume => exact ⟨[],rfl,fun _ _ eq => by cases eq; exact .resume⟩
  | request step =>
    obtain ⟨log,seen_,run⟩ := pair _ _ _ _ _ _ step
    exact ⟨log,seen_,fun x z read => .request (run x z read)⟩
  | enter _ ih =>
    obtain ⟨log,seen_,run⟩ := ih
    exact ⟨log,seen_,fun x z read => .enter (run x z read)⟩

theorem transport (h : Path lhs current a next_ b) :
    Replayed f g get put a b (fun x z => Path rhs current x next_ z) := by
  induction h with
  | refl => exact ⟨[],rfl,fun _ _ eq => by cases eq; exact .refl⟩
  | cons one _ ih =>
    obtain ⟨xs,seen_,front⟩ := single pair one
    obtain ⟨ys,seen',tail⟩ := ih
    refine ⟨xs ++ ys,reads_append.mpr ⟨_,seen_,seen'⟩,?_⟩
    intro x z read
    obtain ⟨y,before,after_⟩ := reads_append.mp read
    exact .cons (front x y before) (tail y z after_)

end ViveProofs.Scheduling.Admission.Dynamic.History
