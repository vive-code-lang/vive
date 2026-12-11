-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Variadic
import Vive.Core.Typing.Traversal

/-! Reassembling projected fields in their original home keeps loans
    to that storage. Each field must be occupied before packing.
    Opening the partition still requires a fresh home for each field. -/
namespace Vive.Core.Check.Flow.AccessFacts
open Typing (Env HasOperands Holds Access partitioned)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat} {dst : Nat}

def MatchesHomes (c : TransferScope) (g : Env) :=
  ∀ a ids, partition c.slot a ids = partition g.slot a ids

theorem MatchesHomes.ordinary (h : MatchesHomes c g) (no : partitioned g op = false) : Unpartitioned c op := by
  unfold Unpartitioned
  split <;> first | trivial | rw [h]; exact no

private theorem packing (part : partition c.slot dst ids)
    (ran : transfer c pc blocked s (.pack dst ids) = .ok out) :
    (Fresh c s dst ∨ (s[dst]? matches some (.partitioned ..))) ∧ ∀ i ∈ ids, Present s i true := by
  simp only [transfer,part,if_true] at ran
  obtain ⟨_,action,_⟩ := bind_ok ran
  change (if (s[dst]! matches .partitioned ..) then _ else _) = _ at action
  by_cases yes : (s[dst]! matches .partitioned ..)
  all_goals
    simp only [yes,if_true,if_false] at action
    obtain ⟨_,test,more⟩ := bind_ok action
    obtain ⟨_,fields,_⟩ := bind_ok more
    refine ⟨?_,fun i hit => required (forM_ok_iff.mp fields i hit)⟩
    first | exact .inr (Typing.partition_slot yes) | exact .inl (writable test)

private theorem opening (part : partition c.slot dst ids)
    (ran : transfer c pc blocked s (.unpack dst ids) = .ok out) :
    Present s dst true ∧ ∀ i ∈ ids, Fresh c s i := by
  simp only [transfer,part,if_true] at ran
  obtain ⟨_,action,_⟩ := bind_ok ran
  obtain ⟨_,test,more⟩ := bind_ok action
  obtain ⟨_,fields,_⟩ := bind_ok more
  exact ⟨required (readOpening_source test),fun i hit => writable (forM_ok_iff.mp fields i hit)⟩

private theorem Fresh.place (h : Fresh c s i) (reuse : Reuse c g) (width : s.size = g.slots.size) (inside : i < g.slots.size) :
    Typing.forgettable (g.slot i) ∨ Holds s i false := h.imp (reuse _ inside) (holds_iff (width ▸ inside)).mpr

private theorem accesses (same : MatchesHomes c g) (part : partitioned g op)
    (reuse : Reuse c g) (width : s.size = g.slots.size) (types : HasOperands g op)
    (ran : transfer c pc blocked s op = .ok out) :
    (Typing.operands op).2 = [] ∧ ∀ p ∈ (Typing.operands op).1, Access g s op p.1 p.2 := by
  have sizes := types.2.1
  have one := part
  unfold partitioned at one
  split at one <;> try contradiction
  · obtain ⟨dst_,items⟩ := packing ((same _ _).trans one) ran
    rw [Typing.Traversal.packing] at sizes ⊢
    refine ⟨rfl,fun p mem => ?_⟩
    have bound := sizes p mem
    rcases List.mem_append.mp mem with child | root
    · obtain ⟨i,member,rfl⟩ := List.mem_map.mp child
      exact ⟨(holds_iff (width ▸ bound)).mpr (items _ (List.mem_reverse.mp member)),.inl part⟩
    cases List.mem_singleton.mp root
    refine ⟨.inl part,?_⟩
    rcases dst_ with fresh_ | split_
    · exact .inl (fresh_.place reuse width bound)
    exact .inr ⟨part,split_⟩
  obtain ⟨src,items⟩ := opening ((same _ _).trans one) ran
  rw [Typing.Traversal.unpacking] at sizes ⊢
  refine ⟨rfl,fun p mem => ?_⟩
  have bound := sizes p mem
  rcases List.mem_append.mp mem with child | root
  · obtain ⟨i,member,rfl⟩ := List.mem_map.mp child
    exact ⟨.inl part,.inl ((items _ (List.mem_reverse.mp member)).place reuse width bound)⟩
  cases List.mem_singleton.mp root
  exact ⟨(holds_iff (width ▸ bound)).mpr src,.inl part⟩

theorem partitioned_reads (same : MatchesHomes c g) (part : partitioned g op)
    (reuse : Reuse c g) (width : s.size = g.slots.size) (types : HasOperands g op)
    (duty : Typing.Obligations g s op) (roots : Sources g s op) (guards : Guarded g op) (apart : Typing.Separates g s op)
    (ran : transfer c pc blocked s op = .ok out) : Typing.Reads g s op := by
  obtain ⟨empty,access⟩ := accesses same part reuse width types ran
  refine ⟨by simp [empty],?_,apart,duty⟩
  intro p mem
  refine ⟨access _ mem,fun w src here => ⟨roots _ mem w _ here,fun ex => ?_⟩⟩
  have bad := guards _ mem w ex _ here
  unfold partitioned at part
  split at part <;> contradiction

end Vive.Core.Check.Flow.AccessFacts
