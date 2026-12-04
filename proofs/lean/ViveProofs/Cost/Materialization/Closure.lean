-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Materialization.Templates

/-! The individual library scans compose into one ordered traversal. Its roots are the direct helper calls of emitted workers and its graph consists of the library procedures they invoke. -/
namespace ViveProofs.Cost.Materialization

open Vive.Core KeyLower

open Keys Helpers
open Diagnostics.KeySources (Request Naming helper)
open Vive.Analysis.Reachable (Scan Reach reachableFromRoots result_of_scan reachableFromRoots_exact)

namespace Library

private theorem append (a : Scan (calls lib) xs seen chosen) (b : Scan (calls lib) ys chosen.reverse result) :
    Scan (calls lib) (xs ++ ys) seen result := by
  induction a with
  | finish => simpa using b
  | skip h _ ih => exact .skip h (ih b)
  | visit h next _ ih => exact .visit h next (by rw [List.append_assoc] at ih; exact ih b)

private theorem inspected (read : includeHelpers lib seen pending = .ok out) :
    Scan (calls lib) pending (names seen) (names out).reverse := by
  have t := trace lib seen pending
  rw [read] at t
  obtain ⟨_,_,walk,_⟩ := t
  exact walk.evidence.2.choose

abbrev Row := Proc × List String

def emit (lib : Program) (rs : List Record) (name : Naming) (h : String → String) (req : Request) :=
  Keys.derive lib rs req.1 req.2 name h

private abbrev State (lib : Program) := MProd (List Proc) (List (Template lib))

private def Adds (f : Request → Result Row) (item : Request) (s : State lib) (out : ForInStep (State lib)) :=
  ∃ d cs ts, f item = .ok (d,cs) ∧ includeHelpers lib s.2 cs = .ok ts ∧ out = .yield ⟨d::s.1,ts⟩

private theorem accumulated {step : Request → State lib → Result (ForInStep (State lib))}
    (run : forIn (xs : List Request) init step = .ok last)
    (each : ∀ item a b, step item a = .ok b → Adds f item a b) :
    ∃ emitted, xs.mapM f = .ok emitted ∧ last.1 = (emitted.map Prod.fst).reverse ++ init.1 ∧
      Scan (calls lib) (emitted.flatMap Prod.snd) (names init.2) (names last.2).reverse := by
  induction xs generalizing init with
  | nil => cases Except.ok.inj run; exact ⟨[],rfl,rfl,.finish⟩
  | cons a xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,hit,run⟩ := Result.bind_ok run
    obtain ⟨d,cs,seen,one,inc,rfl⟩ := each _ _ _ hit
    obtain ⟨ys,more,out,rest⟩ := ih run
    refine ⟨(d,cs)::ys,by simp [List.mapM_cons,one,more,bind,Except.bind,pure,Except.pure],by simpa using out,?_⟩
    exact append (inspected inc) (by simpa using rest)

structure Emission (lib : Program) (rs : List Record) (req : List Request) (name : Naming) (sym : String → String)
    (out : List Proc) where
  primary : List Row
  helpers : List (Template lib)
  workers : req.mapM (emit lib rs name sym) = .ok primary
  closure : reachableFromRoots (primary.flatMap Prod.snd) (calls lib) = .ok (names helpers).reverse
  produced : out = primary.map Prod.fst ++ helpers.map fun d => helper sym d.val

theorem emits (read : input.get = .ok lib) (result : generateFrom input records req name sym = .ok out) :
    Nonempty (Emission lib records req name sym out) := by
  unfold generateFrom at result
  split at result
  · rename_i nil
    cases List.isEmpty_iff.mp nil
    cases result
    exact ⟨⟨[],[],rfl,result_of_scan .finish,rfl⟩⟩
  simp only [pure_bind,read] at result
  obtain ⟨_,hit,result⟩ := Result.bind_ok result
  cases Except.ok.inj hit
  obtain ⟨⟨ds,ts⟩,run,eq⟩ := Result.bind_ok result
  obtain ⟨ys,ok,arr,seen⟩ := accumulated (f:=emit lib records name sym) run (by
    rintro ⟨k,t⟩ ⟨items,includes⟩ ack step_
    obtain ⟨⟨d,uses⟩,recipe,step_⟩ := Result.bind_ok step_
    obtain ⟨helpers,all,step_⟩ := Result.bind_ok step_
    exact ⟨d,uses,helpers,recipe,all,(Except.ok.inj step_).symm⟩)
  refine ⟨⟨ys,ts,ok,result_of_scan seen,?_⟩⟩
  cases eq
  change ds = _ ++ [] at arr
  simp [arr,helper]

variable (r : Emission lib records req name sym out)

abbrev Emission.entries := r.primary.flatMap Prod.snd
abbrev Emission.found := (names r.helpers).reverse

/-- An emitted helper is reachable from a template's library calls.
    Repeated demand appends a single definition across all keys. -/
theorem Emission.inventory : r.found.Nodup ∧ ∀ n, n ∈ r.found ↔ Reach r.entries (calls lib) n :=
  let ⟨once,exact_,_⟩ := reachableFromRoots_exact r.closure
  ⟨once,exact_⟩

theorem Emission.work : ∃ w : Worklist.Work, Worklist.Counted (Vive.Analysis.Reachable.reachableFromRoots_scan r.closure) w ∧
    w.transfers = r.found.length ∧ w.probes = r.entries.length + Worklist.weight (Worklist.degree (calls lib)) r.found ∧
    w.peak ≤ r.entries.length + Worklist.weight (Worklist.growth (calls lib)) r.found := by
  obtain ⟨w,c,t,p,_,peak⟩ := Worklist.reader r.closure
  exact ⟨w,c,t,p,peak⟩

end Library

end ViveProofs.Cost.Materialization
