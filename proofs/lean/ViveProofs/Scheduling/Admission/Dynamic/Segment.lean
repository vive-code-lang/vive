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

def Reaches (e : Engine σ) (p : Checked) (pol : RunPolicy) (f : Frame) (stack : List Continuation) (x : Memory × σ)
    (n : Nat) (target : Frame) (z : Memory × σ) := ∃ tail, e.Path p pol f stack x n target tail z

theorem Reaches.before {x y : Memory × σ} (act : e.step p pol f ks x.1 x.2 (.next g stack y.1) y.2)
    (r : e.Reaches p pol g stack y n q z) : e.Reaches p pol f ks x (n+1) q z :=
  let ⟨_,go⟩ := r; ⟨_,.next act go⟩

theorem Path.inside (run : e.Path p pol f ks x n target tail z) :
    e.Path p pol f (ks ++ saved::stack) x n target (tail ++ saved::stack) z := by
  induction run with
  | here => exact .here
  | next go _ ih => exact .next (go.under saved stack) ih

theorem divided_call (path : e.Path p pol f whole x n target tail z) (where_ : whole = ks ++ saved :: stack) :
    e.Reaches p pol f ks x n target z ∨
    ∃ i j tag slots y, i+j=n ∧ e.Passage p pol f ks x i (.returned tag slots) y ∧
      e.Path p pol (resumeCaller saved tag slots) stack y j target tail z := by
  induction path generalizing ks with
  | here => exact .inl ⟨_,.here⟩
  | next go rest ih =>
    rw [where_] at go
    obtain ⟨out,move,eq⟩ := inner go
    cases out with
    | next =>
      cases eq
      rcases ih rfl with there | ⟨i,j,tag,slots,y,size,first_,last⟩
      · exact .inl (Reaches.before move there)
      · exact .inr ⟨i+1,j,tag,slots,y,by omega,.more move first_,last⟩
    | stop s _ =>
      cases s <;> cases eq
      exact .inr ⟨1,_,_,_,_,Nat.add_comm _ _,.stop move,rest⟩

private theorem Path.member (path : e.Path p pol f ks x n target tail z)
    (inside : Within P f ks) (ok : ViveProofs.Concurrency.Serial.Closed p P) : P target.proc := by
  induction path with
  | here => exact inside.1
  | next move _ ih => exact ih (within move inside ok)

/-- If a prefix leaves a transitively closed call graph,
    it has first returned to its enclosing continuation. -/
theorem Path.crossed (path : e.Path p pol f (saved::stack) x n target tail z)
    (inside : P f.proc) (ok : ViveProofs.Concurrency.Serial.Closed p P) (outside_ : ¬P target.proc) :
    ∃ i j tag slots y, i+j=n ∧ e.Passage p pol f [] x i (.returned tag slots) y ∧
      e.Path p pol (resumeCaller saved tag slots) stack y j target tail z :=
  (divided_call (ks := []) path rfl).resolve_left fun ⟨_,pending⟩ => outside_ (Path.member pending ⟨inside,by simp⟩ ok)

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
