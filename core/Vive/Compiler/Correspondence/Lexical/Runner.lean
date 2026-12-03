-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Sequence
import Vive.Compiler.Correspondence.Lexical.Bindings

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

def after (a : Runner r) (b : Runner s) : Runner (Lexical.after r s) :=
  a.seq (b.cases (.pure Sum.inr))

def select (cond : Scalar) (a : Runner r) (b : Runner s) : Runner (Lexical.select cond r s) :=
  (compute (choice cond)).seq ((a.cases b).cases (.pure Sum.inr))

private def handlers (arms : Arms) {r : Fin arms.size → Action} (cases_ : ∀ i, Runner (r i)) :
    Runner (fun (x : Fin arms.size × Scope) tr out => arms.handler r x.1 x.2 tr out) :=
  let one := fun (i : Fin arms.size) => (cases_ i).seq (.pure (Flow.remove arms[i].names.length))
  ⟨fun n a => (one a.1).task n a.2,fun {_ a _ _} h => (one a.1).sound h,
    fun {a _ _} h => (one a.1).enough h⟩

def inspect (arms : Arms) (e : Scalar) {r : Fin arms.size → Action} (cases_ : ∀ i, Runner (r i)) :
    Runner (arms.run e r) :=
  (compute (arms.subject e)).seq ((handlers arms cases_).cases (.pure Sum.inr))

def iteration (cond : Scalar) (b : Runner r) : Runner (Lexical.iteration cond r) :=
  (select cond b (.pure (fun (s : Scope) => (.inr (.leave s) : Flow)))).seq (.pure Flow.recur)

def count (name : String) (bound : Scalar) (body : Runner r) (rest : Runner s) :
    Runner (Count.run name bound r s) :=
  let pass := after (body.seq (.pure Count.finish)) (compute (Count.advance name))
  after (compute (Count.setup name bound))
    (after (iteration Count.condition pass).loop ((Runner.pure Count.exitScope).seq rest))

private def label (n : Nat) : (e : Option Scalar) → Runner (Labels.body n e)
  | some e => compute (Labels.segment n e)
  | none => ⟨fun _ _ => .done none,(fun h => by cases h),fun h => h.elim⟩

def labels (first : Scalar) (steps : Array (Option Scalar)) : Runner (Labels.run first steps) :=
  let step := fun (i : Fin steps.size) => label steps.size steps[i]
  let work : Runner (Labels.pass steps) :=
    ⟨fun n c => (step c.1).task n c.2,fun {_ c _ _} h => (step c.1).sound h,
      fun {c _ _} h => (step c.1).enough h⟩
  ((compute (Labels.segment steps.size first)).seq (work.loop.cases (.pure id))).seq (.pure _)

end Runner

open Runner (compute) in
def Block.runner : (b : Block) → Runner b.run
  | .labels first steps => .labels first steps
  | .done => .pure Sum.inl
  | .declare n d e b => Runner.after (compute (enter true n.text d e)) (b.runner.seq (.pure Flow.pop))
  | .assign n d e b => Runner.after (compute (enter false n.text d e)) b.runner
  | .effect _ e b => Runner.after (compute (executeEffect e)) b.runner
  | .inspect _ e arms cases_ b => Runner.after (Runner.inspect arms e (fun i => (cases_ i).runner)) b.runner
  | .branch _ e y n b => Runner.after (Runner.select e y.runner n.runner) b.runner
  | .loop _ e body b => Runner.after (Runner.iteration e body.runner).loop b.runner
  | .count n _ v a b => Runner.count n.text v a.runner b.runner
  | .transfer _ again => .pure fun (s : Scope) => (.inr (if again then .again s else .leave s) : Flow)
  | .ret _ v => compute (returnValue v)

def Procedure.runner (p : Procedure) : Runner p.run :=
  (Runner.pure (arguments p)).seq (p.body.runner.cases (.pure Sum.inr))

end Vive.Compiler.Correspondence.Lexical
