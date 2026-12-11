-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Elaboration
import ViveProofs.Scheduling.Scope.Branches
import ViveProofs.Effects.Generation.Statements

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

open Vive.Surface.Elaboration ViveProofs.Parser

def CheckedBlock (xs : Array Stmt) := ∃ s t top done_, Reads (Elaboration.statements xs top) s done_ t

def CheckedStatement (st : Stmt) :=
  ∃ s t cap done_, Reads (Elaboration.statement st cap (fun body _ => Elaboration.statements body)) s done_ t

private theorem eachStep {P : α → Prop} {xs : List α} {step : (x : α) → x ∈ xs → β → Solve (ForInStep β)}
    (work : ∀ x h y s z t, Reads (step x h y) s z t → (∃ next, z = .yield next) ∧ P x)
    (ran : Reads (forIn' xs first step) s last t) : ∀ x ∈ xs, P x := by
  induction xs generalizing s first with
  | nil => simp
  | cons head tail ih =>
    rw [List.forIn'_cons,reads_bind] at ran
    obtain ⟨z,b,done,more⟩ := ran
    obtain ⟨⟨_,rfl⟩,prop⟩ := work _ _ _ _ _ _ done
    exact List.forall_mem_cons.mpr ⟨prop,ih (fun x _ y s z t => work x _ y s z t) more⟩

theorem CheckedBlock.statement (ok : CheckedBlock xs) (has : st ∈ xs) : CheckedStatement st := by
  obtain ⟨xs⟩ := xs
  obtain ⟨s,t,top,done_,run⟩ := ok
  rw [Elaboration.statements,reads_bind] at run
  obtain ⟨_,_,walked,_⟩ := run
  rw [List.forIn'_toArray] at walked
  refine eachStep (P := CheckedStatement) ?_ walked st (Array.mem_toList_iff.mpr has)
  intro x hx y u z v ran
  simp [reads_ite,and_assoc,-Bool.exists_bool] at ran
  rcases ran.2 with ⟨_,_,checked,rfl⟩ | ⟨_,_,checked,rfl⟩ <;>
    exact ⟨⟨_,rfl⟩,u,v,_,_,checked⟩

open Effects.Generation (subblocks)

private theorem observes {α : Type} {xs : Array α} {x : α} {f : {y : α // y ∈ xs} → Solve Bool}
    (ok : Reads (branches site xs.attach f) s flag t) (has : x ∈ xs) :
    ∃ a b c, Reads (f ⟨x,has⟩) a b c := by
  obtain ⟨_,_,_,_,ran,_⟩ := branch_arm ok (x := ⟨x,has⟩) (by simp)
  exact ⟨_,_,_,ran⟩

private theorem absent (no : ¬CheckedBlock xs) : ¬Reads (Elaboration.statements xs top) s b t := fun ok => no ⟨_,_,_,_,ok⟩

theorem CheckedStatement.subblock (ok : CheckedStatement st) (has : body ∈ subblocks st) : CheckedBlock body := by
  obtain ⟨s,t,cap,b,ran⟩ := ok
  cases st <;> simp only [subblocks] at has <;> try simp at has <;> try contradiction
  all_goals unfold Elaboration.statement at ran
  case branch c yes no =>
    simp [and_assoc,-Bool.exists_bool] at ran
    have mem : body ∈ #[yes,no] := by simpa using has
    obtain ⟨_,_,_,_,_,read⟩ := ran
    obtain ⟨_,_,_,h⟩ := observes read mem
    exact ⟨_,_,_,_,h⟩
  case loop c xs =>
    subst body
    apply Classical.byContradiction; intro missing
    simp [nested,absent missing] at ran
  case count name e xs =>
    subst body
    apply Classical.byContradiction; intro missing
    dsimp only at ran
    split at ran <;> simp [nested,reads_ite,absent missing] at ran
  case patternBind tag names value xs =>
    subst body
    apply Classical.byContradiction; intro missing
    simp [nested,reads_ite,absent missing] at ran
    obtain ⟨_,_,_,_,_,_,_,_,test⟩ := ran
    split at test <;> simp [reads_ite,absent missing] at test
  case matchValue tag value arms =>
    simp [and_assoc,-Bool.exists_bool] at ran
    obtain ⟨_,_,_,_,_,_,_,_,read,_⟩ := ran
    obtain ⟨tag,names,mem⟩ := has
    obtain ⟨_,_,_,h⟩ := observes read mem
    rw [reads_bind] at h
    obtain ⟨_,_,_,h⟩ := h
    exact ⟨_,_,_,_,h⟩

end ViveProofs.Scheduling.Scope
