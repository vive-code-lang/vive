-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Tick
import Vive.Analysis.Infinite

/-! Progress means every reachable command has an answer or can move.
    It excludes a blocked request or an unavailable label. With
    functional replies, absence of a finite result then gives one
    infinite sequence of lexical transitions. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
open Vive.Analysis (Infinite)

def Next (send : Dispatch ι ω) (a b : Code ι α × ω) := Tick send a.1 a.2 b.1 b.2

def Endless (send : Dispatch ι ω) (c : Code ι α) (m : ω) := Infinite (Next send) (c,m)

def Live (send : Dispatch ι ω) (c : Code ι α) (m : ω) :=
  (∃ v, c = .done v) ∨ ∃ next z, Tick send c m next z

def Progress (send : Dispatch ι ω) (c : Code ι α) (m : ω) := ∀ {next z}, Path send c m next z → Live send next z

structure Functional (send : Dispatch ι ω) : Prop where
  same : ∀ {env req args m c s d t}, send env req args m c s → send env req args m d t → c = d ∧ s = t

theorem Tick.unique (det : Functional send) (a : Tick send c m x s) : ∀ {y t}, Tick send c m y t → x = y ∧ s = t := by
  induction a with
  | request h =>
    intro _ _ second
    cases second with
    | request g =>
      obtain ⟨rfl,rfl⟩ := det.same h g
      exact ⟨rfl,rfl⟩
  | enter move ih =>
    intro _ _ second
    cases second with
    | enter step =>
      obtain ⟨rfl,rfl⟩ := ih step
      exact ⟨rfl,rfl⟩
    | resume => cases move
  | resume =>
    intro _ _ second
    cases second with
    | enter step => cases step
    | resume => exact ⟨rfl,rfl⟩
  | loop => intro _ _ second; cases second; exact ⟨rfl,rfl⟩

theorem Path.endless (det : Functional send) (p : Path send a s b t) (inf : Endless send a s) : Endless send b t := by
  induction p with
  | refl => exact inf
  | cons h _ ih =>
    obtain ⟨⟨_,_⟩,n,tail⟩ := Infinite.tail inf
    obtain ⟨rfl,rfl⟩ := Tick.unique det h n
    exact ih tail

theorem Endless.unfinished (det : Functional send) (inf : Endless send c m) : ¬ ∃ v z, Finite send c m v z := by
  rintro ⟨v,s,done⟩
  obtain ⟨_,step,_⟩ := Infinite.tail (Path.endless det done inf)
  cases step

theorem Progress.endless {c : Code ι α} (live : Progress send c m) (never : ¬ ∃ v z, Finite send c m v z) : Endless send c m := by
  apply Infinite.coinduct (live := fun t : Code ι α × _ => Path send c m t.1 t.2) Path.refl
  rintro ⟨current,s⟩ p
  rcases live p with ⟨v,h⟩ | ⟨body,z,move⟩
  · cases h
    exact (never ⟨_,_,p⟩).elim
  · exact ⟨(body,z),move,p.trans (.cons move .refl)⟩

theorem Progress.iff (live : Progress send c m) (det : Functional send) :
    Endless send c m ↔ ¬ ∃ v z, Finite send c m v z :=
  ⟨Endless.unfinished det,live.endless⟩

end SmallStep

end Vive.Compiler.Correspondence.Lexical
