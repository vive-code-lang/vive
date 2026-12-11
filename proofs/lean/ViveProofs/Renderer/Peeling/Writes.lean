-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Peeling.Writes

/-! An executed fragment preserves each object's storage type, and
    leaves the complete cell intact outside its set of write targets. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling

def kinds (s : Store) (i : Nat) := (s i).map Cell.ty

structure Changes (permitted : Nat → Prop) (src dst : Store) : Prop where
  typed : kinds dst = kinds src
  keeps : ∀ i, ¬ permitted i → dst i = src i

private theorem unchanged : Changes p s s := ⟨rfl,fun _ _ => rfl⟩

private theorem compose (x : Changes p s t) (y : Changes p t u) : Changes p s u :=
  ⟨y.typed.trans x.typed, fun i out => (y.keeps i out).trans (x.keeps i out)⟩

private theorem assign (perm : p pos) (hit : src pos = some old) :
    Changes p src (put src pos {old with contents := value}) := by
  refine ⟨?_,?_⟩
  · funext j
    by_cases eq : pos = j
    · subst j; simp [kinds,put,hit]
    · simp [kinds,put,eq]
  · intro i out
    have ne : pos ≠ i := fun eq => out (eq ▸ perm)
    simp [put,ne]

private theorem write (can : ∀ i, target addr obj = some i → p i) (hit : State.write s addr obj v = some t) :
    Changes p s.store t.store := by
  unfold State.write at hit
  obtain ⟨old,exists_,rest⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
  cases obj <;> cases done
  · exact assign (can _ rfl) exists_
  · exact unchanged

private theorem action (a : Action) (k : Continuation) (s : State)
    (ok : ∀ i, writes addr a = some i → p i)
    (rest : ∀ s out, k s = some out → Changes p s.store out.store)
    (ran : a.exec addr k s ops = some out) : Changes p s.store out.store := by
  cases a with
  | initializeConst =>
    obtain ⟨_,_,after_⟩ := Option.bind_eq_some.mp ran
    obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp after_
    have after := rest _ _ next
    exact after
  | assign =>
    obtain ⟨_,_,after_⟩ := Option.bind_eq_some.mp ran
    obtain ⟨_,made,next⟩ := Option.bind_eq_some.mp after_
    exact compose (write ok made) (rest _ _ next)
  | branch =>
    obtain ⟨_,_,after_⟩ := Option.bind_eq_some.mp ran
    split at after_
    · cases after_; exact unchanged
    · exact rest _ _ after_
  | overflow =>
    obtain ⟨_,_,first⟩ := Option.bind_eq_some.mp ran
    obtain ⟨_,_,second⟩ := Option.bind_eq_some.mp first
    obtain ⟨_,put_,third⟩ := Option.bind_eq_some.mp second
    obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp third
    have wrote := write ok put_
    split at next
    · cases next; exact wrote
    · exact compose wrote (rest _ _ next)

private theorem steps (xs : List Action) (k : Continuation)
    (ok : ∀ a ∈ xs, ∀ i, writes addr a = some i → p i)
    (rest : ∀ s out, k s = some out → Changes p s.store out.store) :
    ∀ s out, executeWith ops addr xs k s = some out → Changes p s.store out.store := by
  induction xs with
  | nil => exact rest
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    exact fun s _ h => action a _ s head (ih tail) h

theorem effects {f : Fragment} (ok : ∀ a ∈ f.body, ∀ i, writes addr a = some i → p i)
    (ran : f.exec addr s ops = some out) : Changes p s out.store := by
  exact steps _ _ ok (by intro st stop h; cases h; exact unchanged) _ _ ran

theorem types {f : Fragment} (ran : f.exec addr s ops = some out) : kinds out.store = kinds s :=
  (effects (p := fun _ => True) (fun _ _ _ _ => .intro) ran).typed

theorem preserved {f : Fragment} (code : Stable addr i (.transfer f)) (ran : f.exec addr s ops = some out) :
    out.store i = s i :=
  (effects (p := fun j => j ≠ i) (fun a h _ w eq => code a h (eq ▸ w)) ran).keeps i (fun neq => neq rfl)

end ViveProofs.Renderer.Peeling
