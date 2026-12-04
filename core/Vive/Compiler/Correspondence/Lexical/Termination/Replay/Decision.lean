-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Isolation

/-! A finite pure path fixes its result. A positive-length cycle
    witnesses an infinite stream of reductions. Either kind of
    proof composes through a pending sequence. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
variable {send : Dispatch ι Unit}

abbrev Route (send : Dispatch ι Unit) (x y : Code ι α) := Path send x () y ()

def Walk (send : Dispatch ι Unit) (x y : Code ι α) := ∃ z, Tick send x () z () ∧ Route send z y

theorem Walk.route (h : Walk send x y) : Route send x y := by
  obtain ⟨_,a,b⟩ := h; exact .cons a b

theorem Walk.then_ (h : Walk send x y) (g : Walk send y z) : Walk send x z := by
  obtain ⟨_,a,b⟩ := h; exact ⟨_,a,b.trans g.route⟩

theorem Walk.cycle (h : Walk send x x) : Endless send x () := by
  apply Analysis.Infinite.coinduct (live := fun s : Code _ _ × Unit => Route send s.1 x) Path.refl
  rintro ⟨s,u⟩ go
  cases go with
  | refl =>
    obtain ⟨t,step,rest⟩ := h
    exact ⟨(t,()),step,rest⟩
  | cons step rest => exact ⟨(_,()),step,rest⟩

theorem forever (g : Route send c d) (h : Endless send d ()) : Endless send c () := by
  apply Analysis.Infinite.coinduct (live := fun s : Code _ _ × Unit => Route send s.1 d ∨ Endless send s.1 ()) (Or.inl g)
  rintro ⟨a,_⟩ (way|always)
  · cases way with
    | refl =>
      obtain ⟨⟨b,_⟩,step,tail⟩ := Analysis.Infinite.tail h
      exact ⟨(b,()),step,.inr tail⟩
    | cons step rest => exact ⟨(_,()),step,.inl rest⟩
  · obtain ⟨⟨b,_⟩,step,tail⟩ := Analysis.Infinite.tail always
    exact ⟨(b,()),step,.inr tail⟩

theorem nested {c : Code ι α} (h : Endless send c ()) (r : α → Code ι β) : Endless send (.seq c r) () := by
  obtain ⟨run,start,next⟩ := h
  exact ⟨fun n => (.seq (run n).1 r,()),by simp [start],fun n => Tick.enter (next n)⟩

inductive Answer (α : Type) where
  | result (v : α)
  | infinite
  deriving Repr, Inhabited, DecidableEq

def Is (send : Dispatch ι Unit) (code : Code ι α) : Answer α → Prop
  | .result x => Route send code (.done x)
  | .infinite => Endless send code ()

structure Decision (send : Dispatch ι Unit) (code : Code ι α) where
  outcome : Answer α
  checked : Is send code outcome

def Decision.from (way : Route send c d) (dest : Decision send d) : Decision send c :=
  match dest with
  | ⟨.result x,h⟩ => ⟨.result x,way.trans h⟩
  | ⟨.infinite,h⟩ => ⟨.infinite,forever way h⟩

def Decision.after {c : Code ι α} {r : α → Code ι β} (d : Decision send c) (next : (x : α) → Option (Decision send (r x))) :
    Option (Decision send (.seq c r)) :=
  match d with
  | ⟨.result x,h⟩ => (next x).map (Decision.from ((Path.nest h).trans (.cons .resume .refl)))
  | ⟨.infinite,h⟩ => some ⟨.infinite,nested h r⟩

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
