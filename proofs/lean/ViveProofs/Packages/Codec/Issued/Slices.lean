-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Source
import Vive.Core.ExclusiveSlices.Parameters

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Result ExclusiveSlices

set_option maxHeartbeats 1200000 in
private theorem edit_regular (done : editWorker n sourceName name d kind = .ok (v,r)) : Bare v := by
  simp only [editWorker,pure_bind] at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  rename_i allowed
  have leaf : d.nativeLeaf = none := by
    have flags := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
    simpa using flags
  split at done <;> try contradiction
  cases kind <;> cases done <;> exact .inl leaf

private theorem edit_all (done : editTargets records scope n stem ps = .ok (ids,edits)) :
    ∀ d ∈ edits, Bare d.1 := by
  rintro ⟨d,r⟩ found
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,made⟩ := editTargets_produced done _ found
  exact edit_regular made

private theorem pass {c : Prop} [Decidable c] {next : Result α}
    (done : (if c then Except.error reason else next) = .ok v) : next = .ok v := by
  split at done <;> first | contradiction | exact done

private theorem optional (flag : Bool) (a b : Proc) (first : Bare a) (second : Bare b) :
    ∀ d ∈ (if flag then [a,b] else []), Bare d := by
  cases flag <;> simp [first,second]

private theorem generated (h : ValueInputs.addGenerated d names = .ok r) : r.nativeLeaf = d.nativeLeaf := by
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_ok h
  cases h; rfl

private theorem group (given : Bare d) (done : lowerProc records scope ids edits n pairs bound d = .ok g) :
    ∀ q ∈ g.members, Bare q := by
  by_cases empty : (children d).isEmpty
  · simp only [lowerProc,pure_bind,empty,↓reduceIte] at done
    split at done
    · contradiction
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,rows,done⟩ := bind_ok done
    cases done
    simp only [Group.members,List.mem_singleton,forall_eq]
    rcases given with h|h
    · exact .inl h
    · rw [h.1] at rows; cases rows; exact .inr ⟨rfl,h.2⟩
  · have h := Bool.eq_false_iff.mpr empty
    unfold lowerProc at done
    dsimp only at done
    rw [h] at done
    have done := pass done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    have leaf : d.nativeLeaf = none := by
      cases old : d.nativeLeaf
      · rfl
      simp only [old,Option.isSome_some,Bool.false_eq_true,↓reduceIte,pure_bind] at done
      contradiction
    have done := pass done
    obtain ⟨_,_,done⟩ := bind_ok done
    split at done <;> try contradiction
    obtain ⟨spans,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    split at done <;> try contradiction
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨worker,hdr,done⟩ := bind_ok done
    have built : worker.nativeLeaf = none := by
      split at hdr
      · exact (generated (of_mapError hdr)).trans leaf
      · cases hdr; exact leaf
    obtain ⟨_,_,done⟩ := bind_ok done
    split at done
    · cases done
      simp only [Group.members,List.mem_singleton,forall_eq]
      exact .inl built
    · split at done <;> cases done
      all_goals
        simp only [Group.members,List.forall_mem_cons]
        refine ⟨.inl built,.inl leaf,?_⟩
        first | refine ⟨.inl leaf,?_⟩ | skip
        exact optional _ _ _ (.inl leaf) (.inl leaf)

private theorem retagged (ops : List Proc) (ns : String) (h : ∀ d ∈ ops, Bare d) :
    ∀ d ∈ (if ns.isEmpty then ops else ops.map fun q =>
      if q.origin == "<mutslice>" then {q with origin := ns ++ "/<mutslice>"} else q), Bare d := by
  split
  · exact h
  · intro d mem
    obtain ⟨v,hit,rfl⟩ := List.mem_map.mp mem
    split <;> exact h v hit

theorem sliced (given : Parsed p) (done : lower p hs ext pkg retain = .ok (q,ws,a,rs)) :
    ∀ d ∈ q.procs, Bare d := by
  simp only [lower,pure_bind] at done
  split at done
  · obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨⟨_,edits⟩,added,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨groups,run,done⟩ := bind_ok done
    have workers : ∀ d ∈ groups.flatMap Group.members, Bare d := by
      intro d inside
      obtain ⟨g,mem,hit⟩ := List.mem_flatMap.mp inside
      obtain ⟨src,seen,made⟩ := mapM_produced run mem
      exact group (given src seen) made d hit
    have edited : ∀ d ∈ edits.map Prod.fst, Bare d := by
      intro d inside
      obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp inside
      exact edit_all added pair mem
    cases done
    rw [List.forall_mem_append]
    refine ⟨optionalHead _ _ _ (by exact .inl rfl) (retagged _ _ ?_),workers⟩
    simp only [List.forall_mem_cons,List.forall_mem_append]
    refine ⟨by exact .inl rfl,?_,edited⟩
    split
    · simp only [List.mem_singleton,forall_eq]; exact .inl rfl
    · simp
  · cases done; exact given

end ViveProofs.Packages.Codec.Issued
