-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Expressions
import Vive.Compiler.Correspondence.Lexical.SmallStep.Script

/-! A loop's well-founded relation lives on lexical states immediately
    before successive iterations. The finite region derivation covers
    the intervening computation and its requests. Combining the two
    gives strong normalization of the small-step continuation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
def Recurs (r : Region Event α (α ⊕ β)) (y x : α) := ∃ log, r x log (.inl y)
def Descent (r : Region Event α (α ⊕ β)) := WellFounded (Recurs r)

def LabelOrder (first : Scalar) (steps : Array (Option Scalar)) :=
  ∀ {s log t}, (Labels.segment steps.size first s).Run log (.inl t) → Acc (Recurs (Labels.pass steps)) t

theorem Descent.rank {r : Region Event α (α ⊕ β)} (rank : α → Nat) (lt : ∀ {x log y}, r x log (.inl y) → rank y < rank x) : Descent r :=
  Subrelation.wf (fun ⟨_,step⟩ => lt step) (measure rank).wf

def Settles {r : Region Event α β} (send : Dispatch ι ω) (env : ι) (p : Plan ι r) :=
  ∀ x, Ends send (fun v => ∃ log, r x log v) (p.code env x)

namespace Settles
variable {send : Dispatch ι ω} {env : ι}

theorem pure {f : α → β} : Settles send env (.pure f) := fun _ => .done ⟨[],rfl,rfl⟩

theorem blocked : Settles send env (.blocked (α := α) (β := β)) := fun _ => .blocked

theorem compute {f : α → Computation β} (child : Enters send env ok) (calls : ∀ x, Knows ok (f x)) :
    Settles send env (.compute f) :=
  fun x => (calls x).ends child

theorem cases {r : Region Event α γ} {s : Region Event β γ} {a : Plan ι r} {b : Plan ι s}
    (left : Settles send env a) (right : Settles send env b) : Settles send env (a.cases b) := by
  rintro (x|y)
  · exact left x
  · exact right y

theorem seq {r : Region Event α β} {s : Region Event β γ} {a : Plan ι r} {b : Plan ι s}
    (left : Settles send env a) (right : Settles send env b) : Settles send env (a.seq b) := by
  intro x
  refine (left x).seq fun y ⟨_,lhs⟩ => ?_
  exact (right y).weaken fun _ ⟨_,rhs⟩ => ⟨_,_,_,_,lhs,rhs,rfl⟩

theorem indexed {r : σ → Region Event α β} {plans : ∀ i, Plan ι (r i)} (ok : ∀ i, Settles send env (plans i)) :
    Settles send env (.indexed plans) := fun x => ok x.1 x.2

private theorem loopAt {r : Region Event α (α ⊕ β)} {p : Plan ι r} (yes : Settles send env p) (down : Acc (Recurs r) x) :
    Ends send (fun v => ∃ log, Region.Repeat r x log v) (p.loop.code env x) := by
  induction down with
  | intro x _ ih =>
    apply Ends.loop
    refine (yes x).seq ?_
    rintro (more|stop) ⟨_,step⟩
    · exact (ih more ⟨_,step⟩).weaken fun _ ⟨_,rest⟩ => ⟨_,.more step rest⟩
    · exact .done ⟨_,.stop step⟩

theorem loop {r : Region Event α (α ⊕ β)} {p : Plan ι r} (yes : Settles send env p) (down : Descent r) :
    Settles send env p.loop := fun x => loopAt yes (down.apply x)

theorem phase {r : Region Event α (β ⊕ γ)} {s : Region Event β (β ⊕ γ)} {p : Plan ι r} {q : Plan ι s}
    (init : Settles send env p) (work : Settles send env q) (ok : ∀ {x log y}, r x log (.inl y) → Acc (Recurs s) y) :
    Settles send env (p.seq (q.loop.cases (.pure id))) := by
  intro x
  apply (init x).seq
  rintro (y|out) ⟨log,ran⟩
  · exact (loopAt work (ok ran)).weaken fun _ ⟨_,rest⟩ => ⟨_,_,_,_,ran,rest,rfl⟩
  · exact .done ⟨_,_,_,[],ran,⟨rfl,rfl⟩,rfl⟩

variable {r s : Action} {a : Plan ι r} {b : Plan ι s}

theorem after (left : Settles send env a) (right : Settles send env b) : Settles send env ((control ι).after a b) :=
  left.seq (right.cases pure)

theorem select (cond : Covered ok (calls e)) (child : Enters send env ok) (y : Settles send env a) (n : Settles send env b) :
    Settles send env ((control ι).select e a b) :=
  (compute child (fun s => (value _ s cond).asWord.handle)).seq ((y.cases n).cases pure)

theorem iteration (cond : Covered ok (calls e)) (child : Enters send env ok) (run : Settles send env a) :
    Settles send env ((control ι).iteration e a) :=
  (select cond child run pure).seq pure

theorem inspect {arms : Arms} {r : Fin arms.size → Action} {body : ∀ i, Plan ι (r i)}
    (cond : Covered ok (calls e)) (child : Enters send env ok) (branches : ∀ i, Settles send env (body i)) :
    Settles send env ((control ι).inspect arms e body) :=
  (compute child (fun s => (value _ s cond).handle)).seq ((indexed (fun i => (branches i).seq (pure (f := Flow.remove arms[i].names.length)))).cases pure)

theorem count (expr : Covered ok (calls bound)) (child : Enters send env ok) (body : Settles send env a) (rest : Settles send env b)
    (down : Descent (Lexical.iteration Count.condition (Count.pass name r))) :
    Settles send env ((control ι).count name bound a b) := by
  have begin_ : Settles send env (Plan.compute (Count.setup name bound)) := compute child (fun v => (value _ v expr).asWord.handle)
  have bump : Settles send env (Plan.compute (Count.advance name)) := compute child (fun v => (value Count.increment v Covered.nil).asWord.handle)
  exact begin_.after (((iteration Covered.nil child ((body.seq pure).after bump)).loop down).after (pure.seq rest))

end Settles

end Termination

end Vive.Compiler.Correspondence.Lexical
