-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Strict
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Outcomes

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open History (marker)
variable {F : Family α} [Inhabited α] {g : Poller σ}

open Enumeration (Rows)

abbrev Cases (α : Type) := List (List α × Rows (Output (List α)))
abbrev Answer := Option Packet × Memory

def survey (f : κ → Option β) : List κ → Option (List (κ × β))
  | [] => some []
  | x::xs => do
    let y ← f x
    let ys ← survey f xs
    return (x,y)::ys

private theorem splitting (run : survey f (x::xs) = some r) :
    ∃ v rows, f x = some v ∧ survey f xs = some rows ∧ (x,v)::rows = r := by
  cases a : f x <;> cases b : survey f xs <;> simp [survey,a,b] at run
  exact ⟨_,_,rfl,rfl,run⟩

theorem listed (run : survey f xs = some reports) (mem : (x,y) ∈ reports) : f x = some y := by
  induction xs generalizing reports with
  | nil => cases run; cases mem
  | cons _ _ ih =>
    obtain ⟨_,_,value,next_,rfl⟩ := splitting run
    rcases List.mem_cons.mp mem with eq|other
    · cases eq; exact value
    · exact ih next_ other

theorem contains (run : survey f xs = some reports) (hit : x ∈ xs) : ∃ y, (x,y) ∈ reports := by
  induction xs generalizing reports with
  | nil => cases hit
  | cons _ _ ih =>
    obtain ⟨_,_,_,next_,rfl⟩ := splitting run
    rcases List.mem_cons.mp hit with rfl|other
    · exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨y,mem⟩ := ih next_ other
      exact ⟨y,List.mem_cons_of_mem _ mem⟩

def sample (F : Family α) (spec : Result Lexical.Borrowed.Program) (name : String) (pol : RunPolicy) (xs : Actuals)
    (m : Memory) (tries fuel : Nat) (labels : List α) := (Invocation.mk spec name (strict F) pol xs m labels).collect tries fuel

def explore (F : Family α) (spec : Result Lexical.Borrowed.Program) (name : String) (pol : RunPolicy)
    (xs : Actuals) (m : Memory) (letters : List α) (depth tries fuel : Nat) : Option (Cases α) :=
  survey (sample F spec name pol xs m tries fuel) (patterns letters depth)

def results (batch : Cases α) : List Answer := batch.flatMap fun item => item.2.map fun x => (x.2.1,x.2.2.1)

omit [Inhabited α] in
theorem included {batch : Cases α} : (v,n) ∈ results batch ↔
    ∃ labels rows bs tail, (labels,rows) ∈ batch ∧ (bs,v,n,tail) ∈ rows := by
  unfold results
  constructor
  · intro h
    obtain ⟨⟨pre,rows⟩,seen_,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨b,_,_,x⟩,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨pre,rows,b,x,seen_,mem⟩
  · rintro ⟨p,rows,b,x,seen_,mem⟩
    exact List.mem_flatMap.mpr ⟨(p,rows),seen_,List.mem_map.mpr ⟨_,mem,rfl⟩⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
