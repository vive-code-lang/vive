-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Statement
import ViveProofs.Scheduling.Scope.Nested

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration (Solve)
open ViveProofs.Parser (Reads reads_bind reads_ite)

private abbrev Flags := MProd Bool Bool

private theorem each {xs : List Stmt} {f : (x : Stmt) → x ∈ xs → Flags → Solve (ForInStep Flags)}
    (law : ∀ x mem b s t val, Reads (f x mem b) s val t →
      ∃ next, val = .yield next ∧ Flow s t (command x) next.snd)
    (ran : Reads (forIn' xs initial f) s last t) :
    let p := sequence (xs.map command)
    Follows false p s t ∧ (continues p → initial.snd = false → last.snd = false) := by
  induction xs generalizing initial s with
  | nil =>
    rw [List.forIn'_nil] at ran
    cases ran
    exact ⟨.copy rfl rfl rfl,fun _ => id⟩
  | cons x xs ih =>
    rw [List.forIn'_cons,reads_bind] at ran
    obtain ⟨step,_,first,tail⟩ := ran
    obtain ⟨next,rfl,flow,flag⟩ := law x (.head _) _ _ _ _ first
    obtain ⟨used,final_⟩ := ih (fun x _ => law x _) tail
    refine ⟨flow.followed used,fun seen _ => ?_⟩
    obtain ⟨one,two⟩ := continues_followed.mp seen
    exact final_ two (flag one)

private theorem walk {xs : List Stmt} {f : (x : Stmt) → x ∈ xs → Flags → Solve (ForInStep Flags)}
    (ran : Reads (forIn' xs ⟨cap,false⟩ f) s last t)
    (law : ∀ x mem b s t val, Reads (f x mem b) s val t →
      ∃ next, val = .yield next ∧ Flow s t (command x) next.snd) :
    Flow s t (sequence (xs.map command)) last.snd := by
  obtain ⟨used,stop⟩ := each law ran
  exact ⟨used,fun h => stop h rfl⟩

/-- Successful statement inference accounts for observations on
    every lexical continuation and on each transferring path.
    The count proof follows every arm and any finite loop path. -/
theorem block (xs : Array Stmt) (top : Bool := false) : Controls (ofBlock xs) (Elaboration.statements xs top) := by
  induction xs,top using Elaboration.statements.induct
  rename_i xs top ih
  obtain ⟨xs⟩ := xs
  intro s t done_ ok
  rw [Elaboration.statements,reads_bind] at ok
  obtain ⟨⟨cap,flag⟩,_,part,end_⟩ := ok
  cases end_
  rw [List.forIn'_toArray] at part
  rw [block_paths]
  apply walk part
  intro st mem b start stop final_ ran
  have use_ := ih st (Array.mem_toList_iff.mp mem)
  simp [reads_ite,and_assoc,-Bool.exists_bool] at ran
  rcases ran.2 with ⟨_,_,checked,rfl⟩ | ⟨_,_,checked,rfl⟩ <;>
    exact ⟨_,rfl,statement use_ _ _ _ checked⟩

theorem in_scope (accept : Admitted group body) : ∃ plan, Parsed group body plan ∧ ExactlyOnce plan := by
  obtain ⟨_,_,_,h⟩ := accept
  obtain ⟨_,source,once,_⟩ := closed h (fun _ _ => block _)
  exact ⟨_,source,once⟩

theorem admitted (accept : Admitted group body) (parsed : Parsed group body plan) : ExactlyOnce plan := by
  obtain ⟨_,source,once⟩ := in_scope accept
  have original := (scope_iff (path := "")).mpr parsed
  have checked := (scope_iff (path := "")).mpr source
  cases Except.ok.inj (checked.symm.trans original)
  exact once

end ViveProofs.Scheduling.Scope.Usage
