-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Source.Expressions
import ViveProofs.Scheduling.Scope.Usage.Blocks
import ViveProofs.Scheduling.Workers.Source.Plan

namespace ViveProofs.Scheduling.Scope.Usage.Source
open Vive.Surface

open ViveProofs.Surface.Rewrite
open Effects.Generation (subblocks)
open Vive.Surface.Concurrency (readScope scope_tail_size)

/-- The checked nested scope yields both the lexical plan and a
    successful statement check of its full continuation. -/
theorem tail_checked (h : Admitted group raw) :
    ∃ spec, Parsed group raw spec ∧ CheckedBlock spec.tail := by
  obtain ⟨_,_,_,closed⟩ := h
  obtain ⟨plan,_,_,_,parsed,_,_,ran,_⟩ := closed.inferred
  exact ⟨plan,parsed,_,_,false,_,ran⟩

private theorem enclosed_uses (plan : Parsed group raw s) :
    command (.taskScope group raw) = enclosed (ofBlock s.tail) := by
  have ok : readScope "" group raw = .ok ⟨s,scope_tail_size ((scope_iff (path := "")).mpr plan)⟩ := read_iff.mpr plan
  simp only [command,ofStmt,ok]

private theorem alternatives : command (.matchValue t x cases_) = followed (ofExpr x)
    (choice (cases_.toList.map (fun a => ofBlock a.2.2))) := by
  simp [command,ofStmt]
  rw [List.attach_map_val (f := fun a : CaseRow => ofBlock a.2.2)]

private theorem commands {p : Policy} {x y : Stmt} (pair : Statement p x y) (checked : CheckedStatement y)
    (ih : ∀ a b, sizeOf b < sizeOf y → CheckedBlock b → Block p a b → ofBlock a = ofBlock b) :
    command x = command y := by
  cases pair with
  | bind _ val | assign val | unpack val | assignField val | capture val | usingOwner val => exact expressions val
  | ret val => simp [command,ofStmt,expressions val]
  | store i val => simp [command,ofStmt,expressions i,expressions val]
  | transfer | bare => rfl
  | branch cond left l right r =>
    have yes := ih _ _ (by simp; omega) (checked.subblock (by simp [subblocks])) ⟨left,l⟩
    have no := ih _ _ (by simp; omega) (checked.subblock (by simp [subblocks])) ⟨right,r⟩
    simp [command,ofStmt,expressions cond,yes,no]
  | loop cond size body | count cond size body | patternBind cond size body =>
    have same := ih _ _ (by simp; omega) (checked.subblock (by simp [subblocks])) ⟨size,body⟩
    simp [command,ofStmt,expressions cond,same]
  | matchValue input size arms =>
    rw [alternatives,alternatives,expressions input]
    refine congrArg (fun xs => followed _ (choice xs)) ?_
    apply mapped ⟨size,arms⟩
    intro row mem _ h
    cases h with
    | mk n body =>
      have bound := Array.sizeOf_lt_of_mem mem
      exact ih _ _ (by simp at bound ⊢; omega) (checked.subblock (by simp [subblocks]; exact ⟨_,_,mem⟩)) ⟨n,body⟩
  | taskScope n body =>
    obtain ⟨plan,parsed,tail⟩ := tail_checked checked.admitted
    obtain ⟨raw,original,related⟩ := Workers.Source.authored_plan ⟨n,body⟩ parsed
    have bound := scope_tail_size ((scope_iff (path := "")).mpr parsed)
    rw [enclosed_uses parsed,enclosed_uses original,ih _ _ (by simp; omega) tail related.tail]

/-- The paths of the checked continuation are exactly the paths
    of the original source under its declaration renaming. -/
theorem blocks (pair : Block p xs ys) (ok : CheckedBlock ys) : ofBlock xs = ofBlock ys := by
  rw [block_paths,block_paths]
  apply congrArg sequence
  apply mapped pair
  intro st mem _ h
  exact commands h (ok.statement mem) (fun a b lt ran r => blocks r ran)
termination_by sizeOf ys
decreasing_by exact Nat.lt_trans lt (Array.sizeOf_lt_of_mem mem)

end ViveProofs.Scheduling.Scope.Usage.Source
