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

private theorem accumulated (xs : List Request) (rev : List Proc) (seen : List (Template lib))
    (run : generateWorkers lib rs name sym xs rev seen = .ok out) :
    ∃ emitted, ∃ notes : List (Template lib), xs.mapM (emit lib rs name sym) = .ok emitted ∧
      Scan (calls lib) (emitted.flatMap Prod.snd) (names seen) (names notes).reverse ∧
      out = rev.reverse ++ emitted.map Prod.fst ++ notes.map (fun d => helper sym d.val) := by
  induction xs generalizing rev seen with
  | nil =>
    cases run
    exact ⟨[],seen,rfl,.finish,by simp [List.reverseAux_eq,helper]⟩
  | cons x xs ih =>
    obtain ⟨k,t⟩ := x
    obtain ⟨⟨d,cs⟩,one,run⟩ := Result.bind_ok run
    obtain ⟨_,inc,run⟩ := Result.bind_ok run
    obtain ⟨ys,notes,more,rest,last⟩ := ih _ _ run
    refine ⟨(d,cs)::ys,notes,?_,?_,by simpa using last⟩
    · change emit lib rs name sym (k,t) = .ok (d,cs) at one
      simp [List.mapM_cons,one,more,bind,Except.bind,pure,Except.pure]
    · exact append (inspected inc) (by simpa using rest)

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
  obtain ⟨ys,notes,ok,seen,last⟩ := accumulated req [] [] result
  exact ⟨⟨ys,notes,ok,result_of_scan seen,last⟩⟩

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
