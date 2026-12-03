-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions.Reference

/-! Saved continuations determine how the result of an inner execution
    resumes its caller. On fault each saved frame releases its owners
    in the same order as the ordinary machine. -/
namespace Vive.Compiler.Correspondence.Region.Reference
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

def resumed (k : Continuation) (ok : Bool) (s : Slots) : Frame :=
  { k.caller with pc := if ok then k.yes else k.no
                  slots := restoreArgs k.caller.slots k.args (restoreParents k.parents s) }

def unwound (ks : List Continuation) (mem : Memory) := ks.foldl (fun m k => k.caller.slots.foldr (fun slot mem => slot.elim mem (fun v => release v mem)) m) mem

def stacked (outer : List Continuation) : Next → Next
  | .next f ks m => .next f (ks ++ outer) m
  | .stop (.fault why) m => .stop (.fault why) (unwound outer m)
  | .stop (.returned ok s) m =>
    match outer with
    | [] => .stop (.returned ok s) m
    | k::tail => .next (resumed k ok s) tail m

private theorem bind_map (r : Result α) (f g : α → Result Next)
    (h : ∀ a, f a = (g a).map (stacked outer)) :
    (r >>= f) = (r >>= g).map (stacked outer) := by
  cases r with
  | error _ => rfl
  | ok a => exact h a

theorem advance_stack :
    advance p policy f (ks ++ tail) m = (advance p policy f ks m).map (stacked tail) := by
  unfold advance
  split <;> try rfl
  split <;> try rfl
  · simp only [List.foldl_append]; rfl
  · cases ks <;> cases tail <;> rfl
  · apply bind_map
    rintro (_|⟨values,parents⟩)
    · rfl
    · apply bind_map
      intro callee
      split <;> rfl
  · apply bind_map
    intro value
    rfl

variable {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem step_stack (h : Provider.Step p policy oracle f ks m a y b) :
    Provider.Step p policy oracle f (ks++tail) m a (stacked tail y) b := by
  cases h with
  | ordinary ok => exact .ordinary (by rw [advance_stack,ok]; rfl)
  | foreign call =>
    cases call with
    | dispatch ins args proc leaf observed => exact .foreign (.dispatch ins args proc leaf observed)

theorem step_unstack (h : Provider.Step p policy oracle f (ks++tail) m a y b) :
    ∃ x, Provider.Step p policy oracle f ks m a x b ∧ y = stacked tail x := by
  cases h with
  | ordinary ok =>
    rw [advance_stack] at ok
    cases r : advance p policy f ks m with
    | error e => rw [r] at ok; cases ok
    | ok x => rw [r] at ok; exact ⟨x,.ordinary r,(Except.ok.inj ok).symm⟩
  | foreign call =>
    cases call with
    | dispatch ins args proc leaf observed => exact ⟨_,.foreign (.dispatch ins args proc leaf observed),rfl⟩

def withStack (tail : List Continuation) (x : State σ) : State σ := (stacked tail x.1,x.2)

theorem walk_stack (h : Walk (step p policy oracle) n x events y) :
    Walk (step p policy oracle) n (withStack tail x) events (withStack tail y) := by
  induction h with
  | nil => exact .nil
  | @cons x l y _ _ _ s _ ih =>
    rcases x with ⟨x,a⟩; rcases y with ⟨y,b⟩
    cases x with
    | stop _ _ => exact s.elim
    | next _ _ _ => exact Walk.cons (left := l) ⟨s.1,step_stack s.2⟩ ih

/-- Cutting an execution at the end of the inner activation yields
    its own unstacked run and a suffix with the outer frames restored.
    Costs add exactly, including the instruction that returns or faults. -/
theorem walk_unstack (x : State σ) (tail : List Continuation)
    (h : Walk (step p policy oracle) n (withStack tail x) events z) (terminal : ended z) :
    ∃ i y j, ended y ∧ Walk (step p policy oracle) i x [] y ∧
      Walk (step p policy oracle) j (withStack tail y) events z ∧ n = i+j := by
  induction n generalizing x events with
  | zero =>
    cases h
    rcases x with ⟨x,a⟩
    cases x with
    | stop r m => exact ⟨0,(.stop r m,a),0,True.intro,.nil,.nil,rfl⟩
    | next _ _ _ => cases terminal
  | succ n ih =>
    rcases x with ⟨x,a⟩
    cases x with
    | stop r m => exact ⟨0,(.stop r m,a),n+1,True.intro,.nil,h,by omega⟩
    | next f ks m =>
      cases h with
      | @cons _ _ y _ _ _ s rest =>
        rcases y with ⟨y,b⟩
        obtain ⟨rfl,raw⟩ := s
        obtain ⟨v,ran,rfl⟩ := step_unstack raw
        obtain ⟨i,out,j,done,u,v,count⟩ := ih (_,b) rest
        exact ⟨i+1,out,j,done,Walk.cons (left := []) ⟨rfl,ran⟩ u,v,by omega⟩

def depth : Next → Nat
  | .next _ ks _ => ks.length
  | .stop .. => 0

theorem push_at_most_one (s : Provider.Step p policy oracle f [] m a y b) : depth y ≤ 1 := by
  cases s with
  | foreign call => cases call; exact Nat.zero_le _
  | ordinary ok =>
    unfold advance at ok
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact Nat.zero_le _
    · cases ok; exact Nat.zero_le _
    · cases ok; exact Nat.zero_le _
    · obtain ⟨_,_,k⟩ := Result.bind_ok ok
      split at k
      · obtain ⟨_,_,r⟩ := Result.bind_ok k
        split at r <;> cases r
        exact Nat.le_refl _
      · cases k; exact Nat.zero_le _
    · obtain ⟨_,_,k⟩ := Result.bind_ok ok
      cases k; exact Nat.zero_le _

end Vive.Compiler.Correspondence.Region.Reference
