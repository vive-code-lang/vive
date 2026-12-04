-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Inference
import Vive.Core.Typing.Visits
import Vive.Core.Requirements.Duties
import ViveProofs.Packages.WorkerLookup

/-! A cell in the inferred context has a feasible path, independently of scope and local typing. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open Vive.Core.Typing
open Vive.Analysis (Domain)
open Vive.Analysis.Propagation (Saturates Layer)
open ProcFlow (Visited)

private def Filled (code : Array Instr) (t : Flow.Table) :=
  ∀ {pc : Nat} {s}, t[pc]? = some (some s) → Visited code pc

private theorem layer (l : Layer (Flow.rules g) code a b) (seen : Filled code a) : Filled code b := by
  classical
  let cut := b.mapIdx fun i s => if Visited code i then s else none
  have slot {pc : Nat} {x} (hit : b[pc]? = some x) : cut[pc]? = some (if Visited code pc then x else none) := by
    simp [cut,Array.getElem?_mapIdx,hit]
  have keep : (Flow.tables g).le a cut := by
    obtain ⟨len,le⟩ := (Domain.arrays_iff _).mp l.includes
    refine (Domain.arrays_iff _).mpr ⟨by simp [cut,len],?_⟩
    intro i x y hx hy
    obtain ⟨v,at_,incl⟩ := Vive.Analysis.Propagation.at_index l.includes hx
    rw [slot at_] at hy
    by_cases visit : Visited code i
    · rw [if_pos visit] at hy
      cases hy
      exact incl
    rw [if_neg visit] at hy
    cases hy
    cases x
    · exact (Flow.rules g).domain.refl none
    exact (visit (seen hx)).elim
  have least := l.least cut keep (fun i _ _ occupied ins k u edge => by
    have next_ : Visited code k := (seen occupied).edge ins (Next.member edge)
    obtain ⟨v,hit,h⟩ := l.edges i _ _ occupied ins k u edge
    exact ⟨v,by simpa only [if_pos next_] using slot hit,h⟩)
  intro pc s at_
  apply Classical.byContradiction
  intro no
  obtain ⟨_,hx,lower⟩ := Vive.Analysis.Propagation.at_index least at_
  rw [slot at_,if_neg no] at hx
  cases hx
  exact lower

private theorem walk (path : Saturates (Flow.rules g) code a t) (seen : Filled code a) : Filled code t := by
  induction path with
  | stable => exact seen
  | grow l _ _ ih => exact ih (layer l seen)

/-- Every cell populated by the least-layer solver has a syntactic path
    from entry. This only uses the inferred table, before checking scopes. -/
theorem inferred_visited (run : Flow.Inferred g code t) (hit : t[(pc : Nat)]? = some (some pt)) : Visited code pc := by
  have init : Filled code (Flow.start g code) := by
    intro i _ at_
    by_cases eq : i = 0
    · subst i; exact .entry
    simp [Flow.start,Vive.Analysis.Propagation.start,Array.getElem?_setIfInBounds,Ne.symm eq,Array.getElem?_replicate] at at_
  exact walk run init hit

private theorem issued (h : Contexts p plan qs frames) (get : frames[name]? = some t) :
    ∃ q ∈ qs, q.decl.name = name ∧ Flow.Inferred (env p q.decl plan) q.code t := by
  induction h with
  | nil => simp at get
  | external _ _ ih =>
    obtain ⟨q,mem,match_,path⟩ := ih get
    exact ⟨q,List.mem_cons_of_mem _ mem,match_,path⟩
  | @worker q a rest _ _ path _ ih =>
    by_cases eq : q.decl.name = name
    · rw [eq] at get
      simp only [Std.HashMap.getElem?_insert_self] at get
      cases get
      exact ⟨q,.head _,eq,path⟩
    obtain ⟨d,mem,match_,flow⟩ := ih (by simpa [Std.HashMap.getElem?_insert,eq] using get)
    exact ⟨d,List.mem_cons_of_mem _ mem,match_,flow⟩

theorem visits (stages : Contexts p plan p.procs n.frames) (id_ : Packages.WorkerLookup.Exact p) :
    Requirements.Visits p n := by
  intro q mem pc _ on _
  unfold Notes.active Notes.point at on
  cases frame : n.frames[q.decl.name]? <;> rw [frame] at on
  · contradiction
  rename_i t
  obtain ⟨src,member,equal,solver⟩ := issued stages frame
  have id1 := id_ src member
  rw [equal,id_ q mem] at id1
  cases id1
  change (t[pc]?.join).isSome = true at on
  cases h : t[pc]? <;> rw [h] at on
  · contradiction
  rename_i row
  cases row
  · contradiction
  exact inferred_visited solver h

end ViveProofs.Typing.Producer.Protocol
