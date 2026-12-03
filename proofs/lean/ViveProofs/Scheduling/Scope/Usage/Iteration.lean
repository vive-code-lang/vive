-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Pass

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration (Solve)
open ViveProofs.Parser (Reads reads_bind)
open Effects.Generation (Relates)

structure Yields (q : α → Prop) (action : Solve α) : Prop where
  success : Reads action s x t → q x

theorem Yields.bind {m : Solve α} {f : α → Solve β} (post : ∀ x, Yields rule (f x)) :
    Yields rule (m >>= f) := by
  refine ⟨fun ok => ?_⟩
  obtain ⟨x,_,_,k⟩ := (reads_bind ..).mp ok
  exact (post x).success k

theorem Yields.pure {q : α → Prop} (h : q x) : Yields q (pure x) := ⟨fun ok => by cases ok; exact h⟩

def again (ok : β → Prop) (x : ForInStep β) := ∃ b, x = .yield b ∧ ok b

scoped macro "yields" : tactic => `(tactic|
  repeat' first
    | (intro)
    | with_reducible apply Yields.bind
    | with_reducible apply Yields.pure
    | exact ⟨_,rfl,rfl⟩
    | exact ⟨_,rfl,True.intro⟩
    | simp only
    | split)

variable {measure : Nat → β → Prop} {paths : α → Paths}

private theorem list (xs : List α) (f : (x : α) → x ∈ xs → β → Solve (ForInStep β))
    (h : ∀ x hx n b, measure (n+1) b → Checks (paths x) (f x hx b) keep ∧ Yields (again (measure n)) (f x hx b))
    (start : measure xs.length initial) : Checks (sequence (xs.map paths)) (forIn' xs initial f) keep := by
  induction xs generalizing initial with
  | nil => rw [List.forIn'_nil]; exact Still.pure _
  | cons x xs ih =>
    rw [List.forIn'_cons]
    refine ⟨fun ok => ?_⟩
    obtain ⟨val,_,head,tail⟩ := (reads_bind ..).mp ok
    obtain ⟨first,reset⟩ := h x (.head _) xs.length _ start
    obtain ⟨next,rfl,left⟩ := reset.success head
    exact (first.success head).followed ((ih _ (fun x _ n b fits => h x _ n b fits) left).success tail)

theorem iterates {xs : Array α} {f : (x : α) → x ∈ xs → β → Solve (ForInStep β)}
    (h : ∀ x hx n b, measure (n+1) b → Checks (paths x) (f x hx b) keep ∧ Yields (again (measure n)) (f x hx b))
    (start : measure xs.size initial) : Checks (sequence (xs.toList.map paths)) (forIn' xs initial f) keep := by
  have read := list xs.toList (fun x mem => f x (by simpa using mem)) (fun x _ n b => h x _ n b) start
  rw [Array.forIn'_toList] at read
  exact read

theorem steps {xs : Array α} {f : (x : α) → x ∈ xs → β → Solve (ForInStep β)}
    (h : ∀ x hx b, Checks (paths x) (f x hx b) keep)
    (tail : ∀ x hx b, Yields (again fun _ => True) (f x hx b)) :
    Checks (sequence (xs.toList.map paths)) (forIn' xs initial f) keep :=
  iterates (measure := fun _ _ => True) (fun x hx _ b _ => ⟨h x hx b,tail x hx b⟩) True.intro

private theorem take_next {s : Subarray α} (len : s.size = n+1) :
    ∃ x t, Stream.next? s = some (x,t) ∧ t.size = n := by
  unfold Subarray.size at len
  have lt : s.start < s.stop := by omega
  unfold Stream.next? instStreamSubarray
  simp only [lt,↓reduceDIte]
  exact ⟨_,_,rfl,by simp [Subarray.size]; omega⟩

theorem toStream_size (ys : Array β) : (toStream ys).size = ys.size := by simp [toStream,Array.toSubarray,Subarray.size]

theorem paired {xs : Array α} {f : (x : α) → x ∈ xs → β → Solve (ForInStep β)}
    (sub : β → Subarray γ) (init : (sub initial).size = xs.size)
    (h : ∀ x hx b a t, Stream.next? (sub b) = some (a,t) → Checks (paths x) (f x hx b) keep)
    (step_ : ∀ x hx b a t, Stream.next? (sub b) = some (a,t) →
      Yields (again (fun r => sub r = t)) (f x hx b)) :
    Checks (sequence (xs.toList.map paths)) (forIn' xs initial f) keep := by
  apply iterates (measure := fun n b => (sub b).size = n) _ init
  intro x hx n b hb
  obtain ⟨a,t,moved,width⟩ := take_next hb
  refine ⟨h x hx b a t moved,⟨fun ok => ?_⟩⟩
  obtain ⟨next,e,updated⟩ := (step_ x hx b a t moved).success ok
  exact ⟨next,e,(congrArg Subarray.size updated).trans width⟩

end ViveProofs.Scheduling.Scope.Usage
