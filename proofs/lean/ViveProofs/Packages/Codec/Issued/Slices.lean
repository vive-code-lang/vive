-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Inputs
import Vive.Core.ExclusiveSlices.Generation

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Result ExclusiveSlices
open Check (WorkerOrigin)

private def Adapter (q : Proc) := q.nativeLeaf = none ∧ q.isPrivate = true

set_option maxHeartbeats 1200000 in
private theorem edit_regular (done : editWorker n sourceName name d kind = .ok (v,r)) : Adapter v := by
  simp only [editWorker,pure_bind] at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  rename_i allowed
  have leaf : d.nativeLeaf = none := by
    have flags := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
    simpa using flags
  split at done <;> try contradiction
  cases kind <;> cases done <;> exact ⟨leaf,rfl⟩

private theorem pass {c : Prop} [Decidable c] {next : Result α}
    (done : (if c then Except.error reason else next) = .ok v) : next = .ok v := by
  split at done <;> first | contradiction | exact done

private theorem optional (flag : Bool) (a b : Proc) (first : WorkerOrigin xs a) (second : WorkerOrigin xs b) :
    ∀ d ∈ (if flag then [a,b] else []), WorkerOrigin xs d := by
  cases flag <;> simp [first,second]

private theorem generated (h : ValueInputs.addGenerated d ns = .ok r) : Adapter d → Adapter r := by
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_ok h
  cases h; exact id

private theorem mapped_size {xs : Array α} {f : α → Result β} (ok : xs.mapM f = .ok ys) : ys.size = xs.size := by
  have count {a : List α} {b : List β} (run : a.mapM f = .ok b) : b.length = a.length := by
    induction a generalizing b with
    | nil => cases run; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,made,run⟩ := bind_ok run
      cases run
      exact congrArg Nat.succ (ih made)
  rcases xs with ⟨xs⟩
  rcases ys with ⟨ys⟩
  rw [List.mapM_toArray] at ok
  cases h : xs.mapM f <;> simp [h,Functor.map,Except.map] at ok
  subst ys
  exact count h

private theorem group (given : d ∈ xs) (done : lowerProc records scope ids edits n pairs bound d = .ok g) :
    ∀ q ∈ g.members, WorkerOrigin xs q := by
  by_cases empty : (children d).isEmpty
  · simp only [lowerProc,pure_bind,empty,↓reduceIte] at done
    split at done
    · contradiction
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,rows,done⟩ := bind_ok done
    cases done
    simp only [Group.members,List.mem_singleton,forall_eq]
    refine .rewrite _ given rfl ?_
    exact mapped_size rows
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
    have built : Adapter worker := by
      split at hdr
      · exact generated (of_mapError hdr) ⟨leaf,rfl⟩
      · cases hdr; exact ⟨leaf,rfl⟩
    obtain ⟨_,_,done⟩ := bind_ok done
    split at done
    · cases done
      simp only [Group.members,List.mem_singleton,forall_eq]
      exact .adapter built.1 built.2
    · split at done <;> cases done
      all_goals
        simp only [Group.members,List.forall_mem_cons]
        refine ⟨.adapter built.1 built.2,.adapter leaf rfl,?_⟩
        first | refine ⟨.adapter leaf rfl,?_⟩ | skip
        exact optional _ _ _ (.adapter leaf rfl) (.adapter leaf rfl)

theorem slice_origin (done : lower p hs ext pkg retain = .ok (q,ws,a,rs)) :
    ∀ d ∈ q.procs, WorkerOrigin p.procs d := by
  refine generationWith done (fun d m => .rewrite d m rfl rfl) (fun _ leaf hidden => .adapter leaf hidden) ?_ ?_
  · intro base scope n src name origin target d kind v r _ _ _ made
    obtain ⟨leaf,priv⟩ := edit_regular made
    rw [placed_shape]
    exact .adapter leaf priv
  exact fun mem got => group mem got

theorem sliced (given : Parsed p) (done : lower p hs ext pkg retain = .ok (q,ws,a,rs)) :
    ∀ d ∈ q.procs, Bare d := fun _ member => bare given (slice_origin done _ member)

end ViveProofs.Packages.Codec.Issued
