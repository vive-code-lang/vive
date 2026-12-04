-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Cursor

/-! Track a natural-number rank across fallthrough and continue.
    Sequencing accounts for an early continue skipping the next
    statement. A loop decreases when both recurrent exits are strict. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
structure Pace where
  normal : Bool
  again : Bool
  deriving DecidableEq

def Pace.seq (a b : Pace) := Pace.mk (a.normal || b.normal) (a.again && (a.normal || b.again))
def Pace.choices (a b : Pace) := Pace.mk (a.normal && b.normal) (a.again && b.again)
def Pace.implies (a b : Pace) := (b.normal → a.normal) ∧ (b.again → a.again)

def Change (strict : Bool) (before after_ : Nat) := after_ ≤ before ∧ (strict → after_ < before)

theorem Change.same : Change false v v := ⟨Nat.le_refl _,by simp⟩
theorem Change.strict (lt : v < n) : Change true n v := ⟨Nat.le_of_lt lt,fun _ => lt⟩
theorem Change.weaken {b : Bool} (ok : Change a x y) (h : b → a = true) : Change b x y := ⟨ok.1,fun yes => ok.2 (h yes)⟩

theorem Change.then_ (h : Change a x y) (i : Change b y z) : Change (a || b) x z := by
  refine ⟨Nat.le_trans i.1 h.1,?_⟩
  intro strict
  rcases Bool.or_eq_true_iff.mp strict with h₁|h₂
  · exact Nat.lt_of_le_of_lt i.1 (h.2 h₁)
  · exact Nat.lt_of_lt_of_le (i.2 h₂) h.1

abbrev Measure := Scope → Nat

def Travel (rank : Measure) (pace : Pace) (x : Scope) : Flow → Prop
  | .inl s => Change pace.normal (rank x) (rank s)
  | .inr (.again s) => Change pace.again (rank x) (rank s)
  | .inr (.leave s) => Change false (rank x) (rank s)
  | .inr (.answer _) => True

theorem Travel.implies (move : Travel rank a x out) (h : a.implies b) : Travel rank b x out := by
  rcases out with _|(_|_|_) <;> first | exact move | exact Change.weaken move h.1 | exact Change.weaken move h.2

structure Stride (rank : Measure) (body : Action) where
  pace : Pace
  moves : ∀ {x log out}, body x log out → Travel rank pace x out

namespace Stride
variable {f : Measure} {a b : Action}

def done : Stride f Block.done.run where
  pace := ⟨false,true⟩
  moves := fun ⟨_,eq⟩ => by rw [eq]; exact Change.same

def transfer (s : Vive.Surface.Site) (again : Bool) : Stride f (Block.transfer s again).run where
  pace := ⟨true,!again⟩
  moves := fun ⟨_,eq⟩ => by rw [eq]; cases again <;> exact Change.same

def retired (site : Vive.Surface.Site) (e : Option Scalar) : Stride f (Block.ret site e).run where
  pace := ⟨true,true⟩
  moves := fun ran => by rcases (Computation.run_handle ..).mp ran with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> exact True.intro

def labels (first : Scalar) (steps : Array (Option Scalar)) : Stride f (Labels.run first steps) where
  pace := ⟨true,true⟩
  moves := fun ⟨_,_,_,_,⟨_,eq⟩,_⟩ => by rw [eq]; exact True.intro

def effect (e : Scalar) : Stride f (Computation.action (executeEffect e)) where
  pace := ⟨false,true⟩
  moves := fun ran => by
    rcases (Computation.run_handle ..).mp ran with ⟨_|_,_,rfl⟩|⟨_,_,rfl⟩ <;> first | exact True.intro | exact Change.same

def after (left : Stride f a) (right : Stride f b) : Stride f (Lexical.after a b) where
  pace := left.pace.seq right.pace
  moves := by
    rintro x log out ⟨y,_,_,l,r,_⟩
    have first := left.moves l
    cases y with
    | inl s =>
      have next := right.moves r
      rcases out with _|(_|_|_)
      · exact Change.then_ first next
      · exact (Change.then_ first next).weaken (by simp)
      · exact (Change.then_ first next).weaken (fun ok => (Bool.and_eq_true_iff.mp ok).2)
      · exact True.intro
    | inr info =>
      obtain ⟨_,rfl⟩ := r
      cases info <;> first | exact first | exact Change.weaken first (fun ok => (Bool.and_eq_true_iff.mp ok).1)

def select (e : Scalar) (yes : Stride f a) (no : Stride f b) : Stride f (Lexical.select e a b) where
  pace := yes.pace.choices no.pace
  moves := by
    rintro x log out ⟨y,_,_,test,rest,_⟩
    rcases (Computation.run_handle ..).mp test with ⟨_|v,_,rfl⟩ | ⟨_,_,rfl⟩
    · obtain ⟨_,rfl⟩ := rest; exact True.intro
    · simp only [decideBranch] at rest
      split at rest
      · exact (yes.moves rest).implies ⟨(fun h => (Bool.and_eq_true_iff.mp h).1),fun h => (Bool.and_eq_true_iff.mp h).1⟩
      · exact (no.moves rest).implies ⟨(fun h => (Bool.and_eq_true_iff.mp h).2),fun h => (Bool.and_eq_true_iff.mp h).2⟩
    · obtain ⟨_,rfl⟩ := rest; exact True.intro

theorem descent (s : Stride f a) (ok : s.pace.normal ∧ s.pace.again) : Descent (iteration test a) := by
  apply Descent.rank f
  intro _ _ _ run
  obtain ⟨_,_,_,out|out⟩ := entered run
  · exact (s.moves out).2 ok.1
  · exact (s.moves out).2 ok.2

end Stride

end Termination

end Vive.Compiler.Correspondence.Lexical
