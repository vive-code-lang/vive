-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Bound
import ViveProofs.CoreSyntax.Linked.Identifiers

/-! Before the package hides selected exports, every public declaration
    has the spelling and source site of a submitted public declaration.
    The package binder gives each private worker a reserved separator. -/
namespace ViveProofs.Packages.Publication.Naming
open Vive.Core
open Result Admission

def site (q : Proc) := (q.name,q.origin,q.location,q.sourceName)

def Public (xs : List Proc) (v : Proc) := ∃ d ∈ xs, d.isPrivate = false ∧ site v = site d

def Visible (xs : List Proc) (v : Proc) := v.isPrivate = false → Public xs v

def Private (q : Proc) := q.isPrivate = true ∧ '@' ∈ q.name.toList

def Assigned (xs : List Proc) (d : Proc) := Private d ∨ (d.isPrivate = false ∧ Public xs d)

private def identity (d : Proc) := (d.isPrivate,site d)

private theorem staged (done : StagedResults.expand d = .ok r) : identity r = identity d := by
  simp only [StagedResults.expand,pure_bind] at done
  repeat' first | split at done | contradiction | obtain ⟨_,_,done⟩ := bind_ok done
  all_goals cases done; rfl

private theorem value (ok : ValueInputs.expand d = .ok q) : identity q = identity d := by
  obtain ⟨_,before,ok⟩ := bind_ok ok
  have original := staged before
  simp only [pure_bind] at ok
  repeat' first | split at ok | contradiction | obtain ⟨_,_,ok⟩ := bind_ok ok
  all_goals cases ok;exact original

theorem expansion (done : expandInput false d = .ok q) : q.isPrivate = d.isPrivate ∧ site q = site d := by
  apply Prod.mk.inj
  change identity q = identity d
  simp only [expandInput,initialFrame,Bool.false_eq_true,↓reduceIte] at done
  split at done
  · split at done <;> cases done <;> rfl
  have copy := value (Check.atSource_ok done)
  exact copy

private theorem visible (ok : Check.WorkerOrigin xs q) (origins : ∀ d ∈ xs, Visible src d) : Visible src q := by
  cases ok with
  | adapter _ priv => simp [Visible,priv]
  | rewrite d mem shape _ => rw [shape]; exact origins d mem

theorem lowered (tr : ScopeTrace p false deps memo b) : ∀ d ∈ tr.lowered.procs, Visible p.procs d := by
  have first : ∀ d ∈ tr.expanded, Visible p.procs d := by
    intro d m pub
    obtain ⟨src,mem,done⟩ := mapM_produced tr.expand m
    obtain ⟨flag,loc⟩ := expansion done
    exact ⟨src,mem,flag.symm.trans pub,loc⟩
  have second : ∀ d ∈ tr.parallel.procs, Visible p.procs d :=
    fun d m => visible (Check.parallel_origins tr.providers d m).2 first
  exact fun d m => visible (Codec.Issued.slice_origin tr.split d m) second

theorem bound (tr : ScopeTrace p false deps (some memo) b) (mem : d ∈ tr.localScope.procs) : Assigned p.procs d := by
  have per := lowered tr
  rw [(ProcedureScope.bind_lexical tr.bind).ordered] at mem
  obtain ⟨src,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨_,_,_,names⟩ := ProcedureScope.installed_eq tr.bind
  rw [names src i (List.mem_zipIdx_iff_getElem?.mpr hit)]
  cases h : src.isPrivate
  · simp only [ProcedureScope.assignName,h,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact .inr ⟨h,per _ m h⟩
  left
  simp [Private,ProcedureScope.assignName,h]
  exact .inr (.inr (.inl (.head _)))

private theorem floating (ok : Check.floatImplementations scope d = .ok xs) (mem : v ∈ xs) : Private v := by
  obtain ⟨_,first,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases ok
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  have input := of_mapError (show Except.mapError _ _ = .ok _ from first)
  obtain ⟨_,_,input⟩ := bind_ok input
  have priv : d.isPrivate := by
    cases h : d.isPrivate
    · simp [h,throw] at input;cases input
    · rfl
  simp [Private,priv,Proc.floatInstanceName]

theorem local_names (ok : bindBodies p false deps (some memo) = .ok b) (mem : d ∈ b.locals) :
    Assigned p.procs d := by
  obtain ⟨tr⟩ := scope_trace ok
  obtain ⟨src,member,issued⟩ := Codec.Issued.original ok tr mem
  cases issued with
  | ordinary _ h =>
    have old := bound tr member
    rw [h]; exact old
  | family _ _ pass got => exact .inl (floating pass got)

end ViveProofs.Packages.Publication.Naming
