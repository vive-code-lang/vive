-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Divergence
import Vive.Compiler.Correspondence.Scheduling.Total

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}
open Scheduler (World)
open Vive.Compiler.Correspondence.Scheduling (Postcondition Safe Total Accepts driven recording_driven)


abbrev Property := Option Packet → Memory → Prop

def Valid (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals) (m : Memory) (post : Property) :=
  ∀ packet final, Produces src name policy xs m packet final → post packet final

def Correct (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals) (m : Memory) (post : Property) :=
  Valid src name policy xs m post ∧ ∀ bits, Terminates src name policy xs m bits

namespace Certificate
variable (c : Certificate src compiled name target nominal)

def postcondition (xs : Actuals) (h : σ) (post : Property) : Postcondition (World × σ) :=
  fun outcome _ _ (w,k) =>
    ∃ packet slots, outcome = some (packet.isSome,slots) ∧ k = h ∧ emitted xs.length (resultWidth c.proc) packet slots ∧
      returned xs slots ∧ post packet w.memory

def SafeOn (d : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (host : σ) (xs : Actuals) (m : Memory) (post : Property) :=
  let e := c.engine d cfg policy host xs m
  ∀ vote, Safe (driven d c.graph cfg policy vote) (c.postcondition xs host post) e.start e.initial

def TotalOn (d : Hosted.Driver σ) (cfg : RunOptions) (policy : RunPolicy) (host : σ) (xs : Actuals) (m : Memory) (post : Property) :=
  let e := c.engine d cfg policy host xs m
  ∀ vote, Total (driven d c.graph cfg policy vote) (c.postcondition xs host post) e.start e.initial

theorem progress (fit : aligned c.proc xs) :
    ∃ t w k, (c.engine d cfg policy h xs m).run ticks vote = .ok (t,w,k) := by
  unfold engine
  rw [←c.workers.boot_eq]
  exact available c.workers.parallel (c.workers.typed fit)

variable (fit : aligned c.proc xs) (ok : c.assumptions xs m)
include fit ok

/-- Partial correctness for a lexical packet and the complete
    final memory, transferred to all actual host decisions. -/
theorem safe_iff :
    Valid src name policy xs m post ↔ c.SafeOn d cfg policy h xs m post := by
  let e := c.engine d cfg policy h xs m
  constructor
  · intro holds vote ticks
    obtain ⟨t,w,k,run⟩ := c.progress (d := d) (cfg := cfg) (policy := policy) (h := h) (m := m) (ticks := ticks) (vote := vote) fit
    rw [recording_driven]
    change Accepts _ ((e.run ticks vote).map _)
    rw [run]
    cases t with
    | active | joining => trivial
    | returned stop_ held banks =>
      obtain ⟨v,out,read,kept,rfl,fields,loans⟩ := c.explanation fit ok run
      exact ⟨v,out,rfl,kept,fields,loans,holds v w.memory read⟩
  · intro all packet n src_
    obtain ⟨vote,_,ticks,slots,hs,bs,w,run,rfl,values,_⟩ := (c.actual.mp ((c.results (d := d) (cfg := cfg) (host := h) ok).mp src_))
    change e.run ticks vote = _ at run
    have last := all vote ticks
    rw [recording_driven] at last
    change Accepts _ ((e.run ticks vote).map _) at last
    rw [run] at last
    obtain ⟨v,_,eq,_,fields,_,done⟩ := last
    obtain ⟨tag,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    rw [emitted.unique values fields tag]
    exact done

/-- Total correctness over fresh source admissions is equivalent
    to a well-founded tree of actual visits under every voter.
    The postcondition covers successful and refused packets. -/
theorem total_iff :
    Correct src name policy xs m post ↔ c.TotalOn d cfg policy h xs m post := by
  constructor
  · rintro ⟨all,fin⟩ vote
    refine Vive.Compiler.Correspondence.Scheduling.total_iff.mpr ⟨(c.safe_iff fit ok).mp all vote,?_⟩
    intro infinite
    obtain ⟨b,src_⟩ := (c.possible_iff fit ok).mpr ⟨vote,infinite⟩
    exact ((c.divergent fit ok).mp src_) (fin b)
  · intro all
    refine ⟨(c.safe_iff (d := d) (cfg := cfg) (h := h) fit ok).mpr (fun vote => (all vote).safe),fun b => ?_⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨vote,inf⟩ := (c.possible_iff (d := d) (cfg := cfg) (h := h) fit ok).mp ⟨b,(c.divergent fit ok).mpr no⟩
    exact (all vote).finite inf

end Certificate

end ViveProofs.Scheduling.Admission.Dynamic
