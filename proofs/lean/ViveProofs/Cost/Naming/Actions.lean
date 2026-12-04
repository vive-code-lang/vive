-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Fresh
import ViveProofs.Cost.Inlining.State

/-! Composition of the occupied-name span through the emitter’s primitive state operations. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Source Vive.Surface.Export.Inlining
open ViveProofs.Cost.Inlining (ran)
open Worklist (weight)

structure Uses (action : Build α) (k : Nat) : Prop where
  paid : ∀ {s v t}, action s = .ok v t → SpanOf s t k

theorem Uses.le (h : Uses f a) (limit : a ≤ b) : Uses f b := ⟨fun run=>Span.le (h.paid run) limit⟩

theorem Uses.bind {f : Build α} {g : α → Build β} (left : Uses f a) (right : ∀ x, Uses (g x) b) :
    Uses (f >>= g) (a+b) := by
  constructor
  intro s v t hit
  obtain ⟨x,_,one,more⟩ := ran hit
  exact Span.plus (left.paid one) ((right x).paid more)

theorem constant (v : α) (n : Nat) : Uses (pure v) n := by
  constructor
  intro _ _ _ hit
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj hit
  exact Span.empty ..

theorem folded {f : α → β → Build α} (xs : List β) (k : β→Nat)
    (cost : ∀ acc x, Uses (f acc x) (k x)) (init : α) : Uses (xs.foldlM f init) (weight k xs) := by
  induction xs generalizing init with
  | nil => exact constant ..
  | cons x xs ih => exact (cost init x).bind ih

theorem each {f : α → Build Unit} (xs : List α) (k : α → Nat) (ok : ∀ x ∈ xs, Uses (f x) (k x)) :
    Uses (xs.forM f) (weight k xs) := by
  induction xs with
  | nil => exact constant ..
  | cons x xs ih => exact (ok x List.mem_cons_self).bind (fun _=>ih (List.forall_mem_cons.mp ok).2)

def marked (kind : String) := (token kind).toList.reverse.head?.any (!·.isDigit)

theorem marked_tag (h : marked kind) : Tagged (token kind) := by
  unfold marked at h
  cases e : (token kind).toList.reverse with
  | nil => rw [e] at h; contradiction
  | cons x xs =>
    rw [e] at h
    exact ⟨xs.reverse,x,by simpa using congrArg List.reverse e,by simpa using h⟩

theorem external (h : marked kind) : Uses (fresh kind) 1 := ⟨fun ok=>(fresh_used (marked_tag h) ok).1⟩

theorem append (x : Line) : Uses (push x) 0 := by
  constructor
  intro _ _ _ hit
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj hit
  exact Span.empty ..

theorem save (x : String) : Uses (home x) 0 := by
  constructor
  intro _ _ _ hit
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj hit
  exact Span.empty ..

theorem words : Uses frameWord 1 := by
  constructor
  intro s v t hit
  obtain ⟨_,_,get_,rest⟩ := ran hit
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj get_
  dsimp only at rest
  cases e : s.vacantWords with
  | cons x xs =>
    simp only [e] at rest
    obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj rest
    exact Span.empty ..
  | nil =>
    simp only [e,pure_bind] at rest
    obtain ⟨_,_,put,rest⟩ := ran rest
    obtain ⟨_,_,added,keep⟩ := ran rest
    obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj keep
    exact Span.plus ((external (kind:="w") (by decide)).paid put) ((save _).paid added)

theorem relabeled (labels : Surface.Export.Names) (ln : Line) : Uses (relabel labels ln) 1 := by
  unfold relabel
  cases e : (Source.statement ln.words).1
  · exact constant ..
  exact (external (kind:="b") (by decide)).bind (fun _=>constant _ 0)

theorem activation (d homes body slots ret) :
    Uses (activate d homes body slots ret) (if ret.isSome then body.size else 0) := by
  unfold activate
  cases e : ret.isSome <;> simp only [Bool.false_eq_true,if_true,if_false]
  · exact constant ..
  have a := folded body.toList (fun _=>1) relabeled {}
  rw [Worklist.weight_one,Array.length_toList,Array.foldlM_toList] at a
  exact a.bind (fun _=>constant _ 0)

end ViveProofs.Cost.Naming
