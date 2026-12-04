-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Completion

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Scheduling (Diverges driven)
open Vive.Compiler.Correspondence.Lexical hiding Program

/-- An infinite lexical execution under the given decision stream,
    defined on the unbounded small-step source transition. -/
def Diverging (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals) (m : Memory) (b : Bits) :=
  ∃ f, src = .ok f ∧ SmallStep.Diverges (source (Origin.program f) policy) name xs (m,b)

namespace Certificate
variable (c : Certificate src compiled name target nominal) (fit : aligned c.proc xs) (ok : c.assumptions xs m)
include fit ok

theorem divergent : Diverging src name policy xs m b ↔ ¬Terminates src name policy xs m b := by
  have fresh : SmallStep.Ready (source (Origin.program c.front) policy) name xs (m,b) :=
    fun {_ _} path => c.workers.toSequential.ready fit ok.1 path
  simp only [Diverging,Terminates,Produced,c.resolved,Except.ok.injEq,exists_eq_left']
  rw [fresh.diverges_iff]
  simp only [SmallStep.Converges,Prod.exists]

theorem exhausted : Diverging src name policy xs m b ↔ ∀ fuel, evaluate src policy fuel name xs m b = none := by
  have fresh : SmallStep.Ready (source (Origin.program c.front) policy) name xs (m,b) :=
    fun {_ _} path => c.workers.toSequential.ready fit ok.1 path
  simp only [Diverging,evaluate,c.resolved,Except.ok.injEq,exists_eq_left',Except.toOption,Option.bind]
  exact fresh.exhausted_iff.symm

private theorem all_orders (no : ¬Terminates src name policy xs m b) (order : Nat → Nat) :
    (c.engine d cfg policy h xs m).Forever b order := by
  have endless : (c.engine d cfg policy h xs m).Never b := fun {_ _ _ _} t => c.missing fit ok no t
  exact endless.forever (c.workers.model fit) order

/-- A fixed-stream execution diverges lexically iff an infinite
    live execution uses those decisions in the actual host. -/
theorem diverges_iff :
    Diverging src name policy xs m b ↔ (c.engine d cfg policy h xs m).endless b := by
  rw [c.divergent fit ok]
  constructor
  · intro no
    exact (c.all_orders fit ok no id).endless
  · rintro inf ⟨_,_,_,done⟩
    obtain ⟨_,_,_,exact_,_⟩ := (c.exact_iff (d := d) (cfg := cfg) (h := h) ok).mp done
    exact exact_.terminates inf

/-- Divergence holds on every order of turns for the same
    stream, including orders that starve a sibling. -/
theorem forever_iff :
    Diverging src name policy xs m b ↔ (c.engine d cfg policy h xs m).Forever b order :=
  ⟨fun no => c.all_orders fit ok ((c.divergent fit ok).mp no) order,
   fun inf => (c.diverges_iff fit ok).mpr inf.endless⟩

/-- The lexical and physical systems agree on whether some
    admission policy can induce an infinite computation. -/
theorem possible_iff :
    (∃ b, Diverging src name policy xs m b) ↔
      ∃ vote, Diverges (driven d c.graph cfg policy vote) (c.engine d cfg policy h xs m).begin_ := by
  rw [Dynamic.diverges_iff]
  exact exists_congr fun _ => c.diverges_iff fit ok

theorem stock (div : Diverging src name policy xs m b) :
    ∃ votes : Bits, Copies.Stream d c.graph cfg policy (timed votes) (c.engine d cfg policy h xs m).begin_ :=
  ((c.forever_iff fit ok).mp div).stock

end Certificate

end ViveProofs.Scheduling.Admission.Dynamic
