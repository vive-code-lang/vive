-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Header
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! A successful fold resolves the source records in order.
    Every source name is fresh in the set of preceding declarations. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Frontend (RecordSource Vocabulary)
open Vive.Core (Result Record TypeScope)
open Types (Each)
open Std (HashSet)

private abbrev State := MProd (HashSet String) (Array Record)

def Distinct (hs : List RecordSource) := hs.Pairwise (fun a b => a.name ≠ b.name)
def Read (scope : TypeScope) (h : RecordSource) (r : Record) := h.declaration scope.resolve = .ok r

private def extends_ (scope : TypeScope) (item : RecordSource) (state : State) (next : ForInStep State) :=
  ∃ r, Read scope item r ∧ item.name ∉ state.fst ∧
    next = .yield ⟨state.fst.insert item.name,state.snd.push r⟩

private theorem scan {step : RecordSource → State → Result (ForInStep State)}
    (add : ∀ h s t, step h s = .ok t → extends_ scope h s t)
    (done : forIn (hs : List RecordSource) state step = .ok out) :
    ∃ rs, Each (Read scope) hs rs ∧ Distinct hs ∧ (∀ x ∈ hs, x.name ∉ state.fst) ∧
      out.snd.toList = state.snd.toList ++ rs := by
  induction hs generalizing state with
  | nil => cases done; exact ⟨[],.nil,.nil,by simp,by simp⟩
  | cons h hs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨_,first,more⟩ := Header.bind_iff.mp done
    obtain ⟨r,read,fresh,rfl⟩ := add _ _ _ first
    obtain ⟨rs,tail,distinct_,free,eq⟩ := ih more
    have separate : ∀ x ∈ hs, h.name ≠ x.name ∧ x.name ∉ state.fst := by
      intro x mem
      have f := free x mem
      simpa only [HashSet.mem_insert,beq_iff_eq,not_or] using f
    refine ⟨r::rs,.cons read tail,.cons (fun x m => (separate x m).1) distinct_,?_,by simpa using eq⟩
    exact List.forall_mem_cons.mpr ⟨fresh,fun x m => (separate x m).2⟩

def readHeader (path : String) (ln : Vive.Core.Line) := Vive.Core.problemAt ln.location (RecordSource.header path ln)

theorem vocabulary (run : Vive.Frontend.vocabulary files = .ok scope) :
    ∃ hs, (files.flatMapM fun f => f.records.toList.mapM (readHeader f.path)) = .ok hs ∧
      Each (Read scope.types) hs scope.records ∧ Distinct hs := by
  unfold Vive.Frontend.vocabulary at run
  obtain ⟨_,_,run⟩ := Header.bind_iff.mp run
  obtain ⟨raw,source,run⟩ := Header.bind_iff.mp run
  obtain ⟨types,_,run⟩ := Header.bind_iff.mp run
  obtain ⟨⟨seen,rs⟩,made,run⟩ := Header.bind_iff.mp run
  repeat' obtain ⟨_,_,run⟩ := Header.bind_iff.mp run
  cases run
  have result := scan (scope := types) (done := made) (by
    intro item state next hit
    dsimp only at hit
    simp only [HashSet.containsThenInsert_fst,HashSet.containsThenInsert_snd] at hit
    split at hit
    · contradiction
    · rename_i no
      simp only [pure_bind] at hit
      obtain ⟨r,read,eq⟩ := Header.bind_iff.mp hit
      exact ⟨r,Linked.problem_iff.mp read,no,(Except.ok.inj eq).symm⟩)
  obtain ⟨_,reads,sep,_,eq⟩ := result
  simp at eq
  exact ⟨raw,source,eq.symm ▸ reads,sep⟩

theorem identity (h : Read scope raw out) : out.name = raw.name ∧ out.origin = raw.origin ∧ out.isPrivate = raw.isPrivate := by
  unfold Read RecordSource.declaration at h
  simp only [pure_bind] at h
  split at h
  · split at h
    · obtain ⟨_,_,h⟩ := Header.bind_iff.mp h
      cases h
      exact ⟨rfl,rfl,rfl⟩
    · cases h
  generalize Vive.Source.recordMembers raw.fields = members at h
  by_cases valid : (raw.isHostView || raw.isHostOwned || raw.isVariant) &&
      (members.reprC || members.alignment.isSome || members.allocator.isSome)
  · rw [if_pos valid] at h
    cases h
  rw [if_neg valid] at h
  repeat' first
    | obtain ⟨_,_,h⟩ := Header.bind_iff.mp h
    | solve | cases h; exact ⟨rfl,rfl,rfl⟩
    | dsimp only at h
    | split at h

theorem distinct_names (ok : Each (Read scope) hs rs) (sep : Distinct hs) : (rs.map Record.name).Nodup := by
  induction ok with
  | nil => simp
  | @cons h r _ _ head tail ih =>
    rw [List.map_cons,List.nodup_cons]
    obtain ⟨no,rest⟩ := List.pairwise_cons.mp sep
    refine ⟨?_,ih rest⟩
    rintro m
    obtain ⟨r',mem,same⟩ := List.mem_map.mp m
    obtain ⟨y,prior,read⟩ := tail.right mem
    exact no y prior ((identity head).1.symm.trans (same.symm.trans (identity read).1))

end ViveProofs.CoreSyntax.Physical.Nominal
