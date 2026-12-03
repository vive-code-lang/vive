-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Source.Leading
import ViveProofs.Scheduling.Scope.Windows.Order

/-! At an admitted launch, ordinary captures are atomic expressions.
    The window of a partition has a named root, a zero or named lower
    bound and a named upper bound. Resolution retains these exact trees. -/
namespace ViveProofs.Scheduling.Workers.Source
open Vive.Surface
open Vive.Surface.Concurrency (Worker partition? window?)
open ViveProofs.Surface.Rewrite
open ViveProofs.Scheduling.Scope

private inductive Operand : Expr → Prop where
  | name : Operand (.name t)
  | literal : Operand (.literal s n)
  | boolean : Operand (.boolean s b)
  | window (lo : Windows.Lower e first) : Operand (.window (.name root) site e (.name stop))

private theorem unchanged (rel : Expression p x y) (arg : Operand y) : x = y := by
  cases arg <;> cases rel <;> try rfl
  case window.window lo _ _ _ root start stop =>
    cases root; cases stop; cases lo <;> cases start <;> rfl

private theorem window_operand (parsed : Parsed g body plan) (ok : (partition? plan).isSome)
    (wmem : w ∈ plan.workers) (call : w.call = .call label args) (mem : Expr.window root s lo hi ∈ args) :
    Operand (.window root s lo hi) := by
  obtain ⟨part,match_⟩ := Option.isSome_iff_exists.mp ok
  have h := (Windows.parsed_partition ((scope_iff (path := "")).mpr parsed)).mp match_
  obtain ⟨captures,_⟩ := h
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (Array.mem_toList.mpr wmem)
  obtain ⟨_,_,worker,sole,first⟩ := captures.origin hit
  have eq := (Expr.call.inj (call.symm.trans worker)).2
  rw [←eq] at sole
  have only (f : Expr → Bool) (e : Expr) (eq : args.filter f = #[e]) (ok : f (.window root s lo hi) = true) :
      Expr.window root s lo hi = e := by
    have kept : Expr.window root s lo hi ∈ args.filter f := by simp [mem,ok]
    simpa only [eq,Array.mem_singleton] using kept
  rw [only _ _ sole rfl]
  exact .window first

private theorem operand (parsed : Parsed g body plan) (hit : w ∈ plan.workers) (call : w.call = .call label args)
    (mem : x ∈ args) : Operand x := by
  have args_ := parsed.operands w hit
  rw [call] at args_
  have ok := args_ x mem
  cases x <;> try contradiction
  case literal => exact .literal
  case name => exact .name
  case boolean => exact .boolean
  case window => exact window_operand parsed ok hit call mem

/-- A resolved worker with the original binder and precisely the
    argument array the author supplied, including every source site. -/
structure Origin (p : Policy) (raw checked : Worker) : Prop where
  name : raw.name = checked.name
  annotation : Optional p.annotation raw.annotation checked.annotation
  call : ∃ head target args, raw.call = .call head args ∧ checked.call = .call target args ∧ p.call head target

theorem WorkerPair.origin (pair : WorkerPair p raw w) (parsed : Parsed g body plan) (hit : w ∈ plan.workers) :
    Origin p raw w := by
  refine ⟨pair.name,pair.annotation,?_⟩
  have direct := parsed.operands w hit
  have rel := pair.call
  generalize eq : w.call = e at direct rel
  generalize left : raw.call = x at rel
  cases e <;> try contradiction
  case call head args =>
    cases rel with
    | call key size all =>
      have id := Array.ext size fun i a b => unchanged (all i a b) (operand parsed hit eq (Array.getElem_mem b))
      rw [id]
      exact ⟨_,_,_,rfl,rfl,key⟩

theorem Origin.direct (rel : Origin p x y) : Direct edit x.call ↔ Direct edit y.call := by
  obtain ⟨_,_,_,a,b,_⟩ := rel.call
  rw [a,b]; rfl

theorem Origin.window (rel : Origin p x y) : window? x = window? y := by
  obtain ⟨_,_,_,a,b,_⟩ := rel.call
  simp only [window?,a,b]

theorem partition {xs ys : Concurrency.Scope} (pair : Paired (Origin p) xs.workers ys.workers) :
    partition? xs = partition? ys := by
  unfold partition?
  rw [pair.mapM_eq (fun _ _ rel => rel.window)]

end ViveProofs.Scheduling.Workers.Source
