-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Sequence
import Vive.Compiler.Correspondence.Lexical.Bindings
import Vive.Compiler.Correspondence.Lexical.Control

/-! A finite budget unfolds loops into a computation that can suspend
    at each request. Every finite lexical derivation is represented at
    all sufficiently large budgets, independently of how the requests
    are answered. -/
namespace Vive.Compiler.Correspondence.Lexical
structure Runner (r : Region Event α β) where
  task : Nat → α → Computation (Option β)
  sound : ∀ {n a tr b}, (task n a).Run tr (some b) → r a tr b
  enough : ∀ {a tr b}, r a tr b → ∃ n, ∀ {fuel}, n ≤ fuel → (task fuel a).Run tr (some b)

namespace Runner

def pure (f : α → β) : Runner (.pure f) where
  task := fun _ a => .done (some (f a))
  sound := by intro _ _ _ _ h; cases h; exact ⟨rfl,rfl⟩
  enough := by rintro a _ _ ⟨rfl,rfl⟩; exact ⟨0,fun _ => .done⟩

def cases (a : Runner r) (b : Runner s) : Runner (.cases r s) where
  task := fun n => Sum.elim (a.task n) (b.task n)
  sound := by
    rintro _ (x|y) _ _ h
    · exact a.sound h
    · exact b.sound h
  enough := by
    rintro (x|y) _ _ h
    · exact a.enough h
    · exact b.enough h

def seq (a : Runner r) (b : Runner s) : Runner (.seq r s) where
  task := fun n x => (a.task n x).thenSome (b.task n)
  sound := by
    intro _ _ _ _ h
    obtain ⟨_,_,_,l,r,eq⟩ := (Computation.run_thenSome ..).mp h
    exact ⟨_,_,_,a.sound l,b.sound r,eq⟩
  enough := by
    rintro _ _ _ ⟨_,_,_,l,r,eq⟩
    obtain ⟨i,first⟩ := a.enough l
    obtain ⟨j,last⟩ := b.enough r
    exact ⟨max i j,fun large => (Computation.run_thenSome ..).mpr ⟨_,_,_,first (by omega),last (by omega),eq⟩⟩

variable {step : Region Event α (α ⊕ β)}

private def repeatTask (s : Runner step) (fuel : Nat) : Nat → α → Computation (Option β)
  | 0,_ => .done none
  | n+1,x => (s.task fuel x).thenSome (Sum.elim (repeatTask s fuel n) (fun v => .done (some v)))

private theorem completed {s : Runner step} (h : (s.repeatTask fuel n x).Run log (some y)) : step.Repeat x log y := by
  induction n generalizing x log with
  | zero => cases h
  | succ n ih =>
    obtain ⟨a|b,_,_,run,tail,rfl⟩ := (Computation.run_thenSome ..).mp h
    · exact .more (s.sound run) (ih tail)
    · cases tail; simp; exact .stop (s.sound run)

private theorem sufficient (s : Runner step) (h : step.Repeat x log y) :
    ∃ n, ∀ {fuel laps}, n ≤ fuel → n ≤ laps → (s.repeatTask fuel laps x).Run log (some y) := by
  induction h with
  | stop last =>
    obtain ⟨i,one⟩ := s.enough last
    refine ⟨i+1,?_⟩
    rintro k (_|t) size count
    · omega
    · exact (Computation.run_thenSome ..).mpr ⟨_,_,[],one (by omega),.done,by simp⟩
  | more body _ ih =>
    obtain ⟨i,one⟩ := s.enough body
    obtain ⟨j,many⟩ := ih
    refine ⟨max i (j+1),?_⟩
    rintro k (_|t) size count
    · omega
    · exact (Computation.run_thenSome ..).mpr ⟨_,_,_,one (by omega),many (by omega) (by omega),rfl⟩

def loop (s : Runner step) : Runner (.Repeat step) where
  task := fun n => s.repeatTask n n
  sound := completed
  enough := fun h => by
    obtain ⟨n,all⟩ := s.sufficient h
    exact ⟨n,fun a => all a a⟩

def compute (f : α → Computation β) : Runner (Computation.action f) where
  task := fun _ a => (f a).lift
  sound := (Computation.run_lift _).mp
  enough := fun h => ⟨0,fun _ => (Computation.run_lift _).mpr h⟩

private def indexed {ι α β : Type} {r : ι → Region Event α β} (part : ∀ i, Runner (r i)) :
    Runner (fun (x : ι × α) => r x.1 x.2) :=
  ⟨fun n x => (part x.1).task n x.2,fun {_ x _ _} h => (part x.1).sound h,
    fun {x _ _} h => (part x.1).enough h⟩

def control : Control (@Runner) where
  pure := pure
  compute := compute
  seq := seq
  cases := cases
  loop := loop
  indexed := indexed
  blocked := ⟨fun _ _ => .done none,(fun h => by cases h),fun h => h.elim⟩

def after (a : Runner r) (b : Runner s) : Runner (Lexical.after r s) :=
  control.after a b

def select (cond : Scalar) (a : Runner r) (b : Runner s) : Runner (Lexical.select cond r s) :=
  control.select cond a b

def inspect (arms : Arms) (e : Scalar) {r : Fin arms.size → Action} (cases_ : ∀ i, Runner (r i)) :
    Runner (arms.run e r) :=
  control.inspect arms e cases_

def iteration (cond : Scalar) (b : Runner r) : Runner (Lexical.iteration cond r) :=
  control.iteration cond b

def count (name : String) (bound : Scalar) (body : Runner r) (rest : Runner s) :
    Runner (Count.run name bound r s) :=
  control.count name bound body rest

def labels (first : Scalar) (steps : Array (Option Scalar)) : Runner (Labels.run first steps) :=
  control.labels first steps

end Runner

def Block.runner : (b : Block) → Runner b.run := Runner.control.block
def Procedure.runner (p : Procedure) : Runner p.run := Runner.control.procedure p

end Vive.Compiler.Correspondence.Lexical
