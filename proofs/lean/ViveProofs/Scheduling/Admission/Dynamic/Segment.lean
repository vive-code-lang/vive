-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Stack

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation)
open ViveProofs.Concurrency.Serial (Known Within)

/-- A counted prefix of nonterminal instructions through an
    active frame and its current stack of continuations. -/
inductive Segment (r : Rule σ) : Frame → List Continuation → Memory × σ → Nat → Frame → List Continuation → Memory × σ → Prop where
  | here : Segment r f ks x 0 f ks x
  | next {x y : Memory × σ} (go : r f ks x.1 x.2 (.next h stack y.1) y.2)
      (rest : Segment r h stack y n q tail z) : Segment r f ks x (n+1) q tail z

theorem Segment.append (before : Segment r f ks x i g stack y) (after_ : Segment r g stack y j q tail z) :
    Segment r f ks x (i+j) q tail z := by
  induction before with
  | here => simpa using after_
  | next one _ ih =>
    rw [Nat.succ_add]
    exact .next one (ih after_)

namespace Engine
abbrev Path (e : Engine σ) (p : Checked) (pol : RunPolicy) := Segment (e.step p pol)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open ParallelReturn (withCaller resumeCaller)

/-- If a prefix leaves a transitively closed call graph,
    it has first returned to its enclosing continuation. -/
private theorem crossed (path : e.Path p pol f whole x n target tail z) (where_ : whole = ks ++ saved :: stack)
    (inside : Within P f ks) (ok : ViveProofs.Concurrency.Serial.Closed p P) (outside_ : ¬ P target.proc) :
    ∃ i j tag slots y, i+j=n ∧ e.Passage p pol f ks x i (.returned tag slots) y ∧
      e.Path p pol (resumeCaller saved tag slots) stack y j target tail z := by
  induction path generalizing ks with
  | here => exact (outside_ inside.1).elim
  | next go rest ih =>
    rw [where_] at go
    obtain ⟨out,move,eq⟩ := inner go
    cases out with
    | next =>
      cases eq
      obtain ⟨i,j,tag,slots,y,size,first_,last⟩ := ih rfl (within move inside ok) outside_
      exact ⟨i+1,j,tag,slots,y,by omega,.more move first_,last⟩
    | stop s _ =>
      cases s <;> cases eq
      exact ⟨1,_,_,_,_,Nat.add_comm _ _,.stop move,rest⟩

theorem Path.crossed (path : e.Path p pol f (saved::stack) x n target tail z)
    (inside : P f.proc) (ok : ViveProofs.Concurrency.Serial.Closed p P) (outside_ : ¬P target.proc) :
    ∃ i j tag slots y, i+j=n ∧ e.Passage p pol f [] x i (.returned tag slots) y ∧
      e.Path p pol (resumeCaller saved tag slots) stack y j target tail z :=
  Engine.crossed (ks := []) path rfl ⟨inside,by simp⟩ ok outside_

private theorem placed (first_: e.Passage p pol f ks x i out y) (ret : out = .returned tag slots)
    (tail : e.Path p pol (resumeCaller saved tag slots) stack y j target rest z) :
    e.Path p pol f (ks ++ saved :: stack) x (i+j) target rest z := by
  induction first_ with
  | stop last =>
    cases ret
    rw [Nat.add_comm 1]
    exact .next (last.under saved stack) tail
  | more go _ ih =>
    rw [Nat.succ_add]
    exact .next (go.under saved stack) (ih ret tail)

theorem Path.after (first_ : e.Passage p pol f [] x i (.returned tag slots) y)
    (next : e.Path p pol (resumeCaller saved tag slots) stack y j target rest z) :
    e.Path p pol f (saved::stack) x (i+j) target rest z := placed first_ rfl next

end Engine

end ViveProofs.Scheduling.Admission.Dynamic
