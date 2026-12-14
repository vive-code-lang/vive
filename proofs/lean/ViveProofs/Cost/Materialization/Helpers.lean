-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Worklist.Attempt
import ViveProofs.Diagnostics.KeySources.Recipe

/-! The key library helper closure visits a fresh symbol once. Its ordered probe trace is bounded through success or the first missing helper. -/
namespace ViveProofs.Cost.Materialization

open Vive.Core

open Keys
open Diagnostics.KeySources (chosen)
open Worklist (Attempt Work)

namespace Helpers

def names (seen : List (Template lib)) := seen.map (·.val.name)

def calls (lib : LibrarySource) (n : String) := (template lib n).map (callees ·.val)

def reserve (ps : List Proc) (seen : List String) :=
  (ps.map fun d => if d.name ∈ seen then 0 else (callees d).length).sum

private theorem decreases (ps : List Proc) (seen : List String) (n) : reserve ps (n :: seen) ≤ reserve ps seen := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons d ps ih =>
    unfold reserve at *
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> simp_all) ih

private theorem debit (m : d ∈ ps) (unused : d.name ∉ seen) :
    (callees d).length + reserve ps (d.name :: seen) ≤ reserve ps seen := by
  induction ps with
  | nil => cases m
  | cons x xs ih =>
    change _ + ((if x.name ∈ d.name :: seen then _ else _) + reserve xs (d.name :: seen)) ≤
      (if x.name ∈ seen then _ else _) + reserve xs seen
    rcases List.mem_cons.mp m with rfl | next
    · simp [unused,decreases]
    have later := ih next
    have h : (if x.name ∈ d.name :: seen then 0 else (callees x).length) ≤
        if x.name ∈ seen then 0 else (callees x).length := by split <;> simp_all
    omega

def budget (lib : LibrarySource) (pending : List String) (seen : List (Template (supplied lib))) :=
  pending.length + reserve (supplied lib).procs (names seen)

private theorem not_seen (seen : List (Template lib)) (n : String) :
    seen.any (fun d => d.val.name == n) = (names seen).contains n := by
  apply Bool.eq_iff_iff.mpr
  simp [names]

private theorem expands {seen : List (Template (supplied lib))} {pending : List String} (read : template lib n = .ok d)
    (new_ : ¬seen.any (·.val.name == n)) :
    budget lib (callees d.val ++ pending) (d::seen) ≤ budget lib pending seen := by
  have found := List.find?_some (chosen read)
  have eq : d.val.name = n := beq_iff_eq.mp found
  have used : d.val.name ∉ names seen := by rw [eq,←List.contains_iff_mem,←not_seen]; exact new_
  have hit := debit d.property used
  simp only [budget,List.length_append,show names (d::seen) = d.val.name :: names seen from rfl]
  omega

def remaining (lib : LibrarySource) (out : Result (List (Template (supplied lib)))) :=
  match out with | .ok xs => reserve (supplied lib).procs (names xs) | .error _ => 0

def Inspects (lib : LibrarySource) (seen : List (Template (supplied lib))) (pending : List String)
    (result : Result (List (Template (supplied lib)))) :=
  ∃ inspected w, Attempt (calls lib) pending (names seen) inspected (result.map (fun xs => (names xs).reverse)) w ∧
    w.probes + remaining lib result ≤ budget lib pending seen

/-- Source calls pay for their first inspection. Each new helper introduces
    at most its own direct calls. The reserve survives between requests. -/
theorem trace (lib : LibrarySource) (seen : List (Template (supplied lib))) (pending : List String) :
    Inspects lib seen pending (includeHelpers lib seen pending) := by
  rw [includeHelpers.eq_def]
  cases pending with
  | nil => exact ⟨_,_,.finish,by simp [remaining,budget,pure,Except.pure]⟩
  | cons n pending =>
    dsimp only
    by_cases prior : seen.any (·.val.name == n)
    · rw [if_pos prior]
      obtain ⟨xs,w,run,b⟩ := trace lib seen pending
      exact ⟨_,_,.skip (not_seen seen n ▸ prior) run,by simp only [budget,List.length_cons] at *; omega⟩
    rw [if_neg prior]
    have unused : (names seen).contains n = false := by rw [←not_seen]; exact Bool.eq_false_iff.mpr prior
    cases read : template lib n with
    | error e =>
      have why : calls lib n = .error e := by simp [calls,read,Except.map]
      exact ⟨_,_,.stop unused why,by simp [remaining,budget,bind,Except.bind];omega⟩
    | ok d =>
      obtain ⟨xs,w,run,b⟩ := trace lib (d::seen) (callees d.val ++ pending)
      have h := expands (pending:=pending) read prior
      have got := List.find?_some (chosen read)
      have eq : d.val.name = n := beq_iff_eq.mp got
      have v : calls lib n = .ok (callees d.val) := by simp [calls,read,Except.map]
      rw [show names (d::seen) = n :: names seen from congrArg (· :: _) eq] at run
      exact ⟨_,_,.step unused v run,by simp only [budget,List.length_cons,bind,Except.bind] at *; omega⟩
termination_by budget lib pending seen
decreasing_by
  · simp [budget]
  · have := expands (pending:=tail) read prior
    simp only [budget,List.length_cons] at *
    omega

def Has (lib : Program) (n : String) := n ∈ lib.procs.map (·.name)

def Closed (lib : Program) := ∀ d ∈ lib.procs, ∀ n ∈ callees d, Has lib n

theorem Has.read (h : Has (supplied lib) n) : ∃ d, template lib n = .ok d := by
  obtain ⟨d,m,e⟩ := List.mem_map.mp h
  have ok : ((supplied lib).procs.find? (·.name == n)).isSome := List.find?_isSome.mpr ⟨d,m,beq_iff_eq.mpr e⟩
  unfold template
  split
  · rename_i e err
    simp [supplied,err,Except.toOption] at ok
  rename_i library loaded
  simp only [supplied,loaded,Except.toOption,Option.getD_some] at ok
  split
  · rename_i h
    rw [h] at ok
    contradiction
  exact ⟨_,rfl⟩

private theorem valid (h : Closed (supplied lib)) (ready : ∀ n ∈ pending, Has (supplied lib) n)
    (attempt : Attempt (calls lib) pending seen xs out w) : out.isOk := by
  induction attempt with
  | finish => rfl
  | stop _ bad =>
    obtain ⟨_,got⟩ := (ready _ List.mem_cons_self).read
    simp [calls,got,Except.map] at bad
  | skip _ _ ih => exact ih (List.forall_mem_cons.mp ready).2
  | step _ read _ ih =>
    obtain ⟨current,rest⟩ := List.forall_mem_cons.mp ready
    obtain ⟨d,got⟩ := current.read
    simp [calls,got,Except.map] at read
    apply ih
    rw [←read]
    exact List.forall_mem_append.mpr ⟨h _ d.property,rest⟩

theorem included (h : Closed (supplied lib)) (ready : ∀ n ∈ pending, Has (supplied lib) n) (seen : List (Template (supplied lib))) :
    ∃ out, includeHelpers lib seen pending = .ok out := by
  obtain ⟨_,_,walk,_⟩ := trace lib seen pending
  have ok := valid h ready walk
  cases e : includeHelpers lib seen pending
  · rw [e] at ok;contradiction
  exact ⟨_,rfl⟩

end Helpers

end ViveProofs.Cost.Materialization
