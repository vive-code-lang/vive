-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Sharing.Scalar
import Vive.Core.ScalarInputs.Requests

/-! Finite read-only plans compose. The resulting input inventory
    retains all forwarded positions demanded by the public header. -/
namespace Vive.Core
open Typing

namespace Typing

private def union (xs ys : Shared) : Shared := .ofList (xs.toList ++ ys.toList)

private theorem member_union {x : Input} : x ∈ union xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  simp [union,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

private theorem Retains.both (a : Retains p on xs) (b : Retains p on ys) : Retains p on (union xs ys) := by
  intro key m
  obtain left | right := member_union.mp (show key ∈ union xs ys by simpa using m)
  · obtain ⟨q,hit,s,slot,safe,sites⟩ := a _ (by simpa using left)
    refine ⟨q,hit,s,slot,safe,fun loc mem active => ?_⟩
    obtain ⟨keep,done⟩ := sites loc mem active
    exact ⟨keep,fun child here => member_union.mpr (.inl (done child here))⟩
  obtain ⟨q,hit,s,slot,safe,sites⟩ := b _ (by simpa using right)
  refine ⟨q,hit,s,slot,safe,fun loc mem active => ?_⟩
  obtain ⟨keep,done⟩ := sites loc mem active
  exact ⟨keep,fun child here => member_union.mpr (.inr (done child here))⟩

theorem Contracts.Shares.collect {keys : List Input}
    (all : ∀ seed ∈ keys, ∃ inputs, seed ∈ inputs ∧ Retains p on inputs) : Shares p on keys := by
  induction keys with
  | nil => exact ⟨{},by simp [Retains],by simp⟩
  | cons k ks ih =>
    obtain ⟨xs,head,first⟩ := all k (by simp)
    obtain ⟨ys,last,each⟩ := ih (fun j mem => all j (List.mem_cons_of_mem k mem))
    refine ⟨union xs ys,first.both last,fun j mem => member_union.mpr ?_⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl head
    exact .inr (each _ rest)

end Typing

namespace ScalarInputs
open Result

theorem indexed_lookup (p : Checked) : (Forwarding.indexed p).find? = p.findProc? :=
  funext (Contracts.indexed p)

theorem guarded_lookup (run : checkRequiredReadOnly p = .ok ()) (found : p.findProc? q.decl.name = some q)
    (member : q ∈ p.procs) (guard_ : key ∈ Contracts.guarded (env p q.decl plan)) : ReadPlan p key := by
  simp only [Contracts.guarded,List.getElem?_toArray] at guard_
  obtain ⟨idx,asked,hit⟩ := List.mem_flatMap.mp guard_
  change key ∈ (if q.decl.args[idx]?.any (·.ty.isScalar) then [(q.decl.name,idx)] else []) at hit
  split at hit <;> try contradiction
  rename_i scalar
  cases List.mem_singleton.mp hit
  obtain ⟨s,slot,read⟩ := admittedReads run q member idx asked
  simp [slot] at scalar
  exact accepts_plan found (indexed_lookup _) (read.scalar scalar)

theorem guarded_plan (run : checkRequiredReadOnly p = .ok ()) (names : (p.procs.map (·.decl.name)).Nodup)
    (member : q ∈ p.procs) (guard_ : key ∈ Contracts.guarded (env p q.decl plan)) : ReadPlan p key :=
  guarded_lookup run (findDecl?_named names member) member guard_

end ScalarInputs
end Vive.Core

