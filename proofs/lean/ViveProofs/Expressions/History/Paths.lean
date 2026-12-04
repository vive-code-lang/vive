-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Tracked
import ViveProofs.Divergence.Caller

/-! A complete history from an intermediate worker starts at the
    current receipt index. A finite caller prefix leading to it
    preserves that history. A saved continuation also preserves
    a diverging child's entire indexed path. -/
namespace ViveProofs.Expressions.History
open Vive.Core Reference Vive.Compiler.Correspondence
open Progress (Tape count bump Allowed Records)
open Vive.Analysis (Infinite)

namespace Physical
open ViveProofs.Divergence (Configuration Continues Diverges Segment)
variable {o : Provider.Oracle σ} {x y : Configuration (σ × Nat)}

def index (x : Configuration (σ × Nat)) := x.host.2

def follows (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ) := Continues g policy (replay o t)

def Keeps (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (t : Journal σ) :=
  Tracked (follows g policy o t) index t

private theorem clips : Clips (follows g policy o) index := by
  intro t a b move
  exact Span.step (o := o) move

private theorem unique : Unique (follows g policy o t) := by
  rintro _ ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ a b
  obtain ⟨eq,host⟩ := (Provider.Step.comparison a b).resolve_right fun h => h.disagrees (functional (oracle := o))
  cases eq; cases host; rfl

theorem barrier (path : Segment g policy (replay o t) x y) (le : index x ≤ k)
    (run : Diverges g policy (replay o (cut t k)) x) : index y ≤ k := by
  induction path with
  | nil => exact le
  | cons move _ ih =>
    obtain ⟨_,next,more⟩ := run.tail
    have part := clips (o := o) next
    cases unique (o := o) move part.recover
    exact ih (part.bound le) more

private theorem route (path : Nat → Configuration σ) (steps : ∀ k, Continues g policy oracle (path k) (path (k+1))) (k i : Nat) :
    Segment g policy oracle (path i) (path (i+k)) := by
  induction k generalizing i with
  | zero => exact .nil
  | succ k ih =>
    refine .cons (steps i) ?_
    rw [show i+(k+1)=i+1+k by omega]; exact ih _

theorem Keeps.complete (h : Keeps g policy o t x) :
    CompleteAt (fun p => Diverges g policy (replay o p) x) t (index x) := by
  refine ⟨Tracked.infinite h,?_⟩
  obtain ⟨path,rfl,steps,done⟩ := h
  intro i valid hit cancelled
  obtain ⟨k,high⟩ := done i hit
  have bound := barrier (route path steps k 0) valid cancelled
  rw [Nat.zero_add] at bound
  exact Nat.not_lt.mpr bound high

theorem complete_at : Keeps g policy o t x ↔ CompleteAt (fun p => Diverges g policy (replay o p) x) t (index x) :=
  ⟨Keeps.complete,Tracked.from_cut clips⟩

theorem traced : history g policy o root t ↔ Keeps g policy o t (marked root) :=
  precise.trans (CompleteAt.zero.symm.trans complete_at.symm)

theorem Keeps.prior (path : Segment g policy (replay o t) x y) (h : Keeps g policy o t y) : Keeps g policy o t x := by
  induction path with
  | nil => exact h
  | cons step _ ih => exact Tracked.first step (ih h)

theorem Keeps.under (h : Keeps g policy o t x) (saved : Machine.Continuation) (rest : List Machine.Continuation) :
    Keeps g policy o t (x.under saved rest) :=
  Tracked.lift (left := follows g policy o t) (right := follows g policy o t) (index := index) (idx := index)
    (fun a => a.under saved rest) (fun _ _ step => Continues.under step saved rest) (fun _ => rfl) h

end Physical

end ViveProofs.Expressions.History
