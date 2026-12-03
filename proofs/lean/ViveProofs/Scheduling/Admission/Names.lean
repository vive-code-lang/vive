-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Catalog
import ViveProofs.Scheduling.Admission.Order.Decision

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (Denials)
open Order (Vote Rank Chain eligible height denialKey)
abbrev Key := String × String
abbrev Decisions := List (Key × Bool)

/-- A prefix of the lexical jobs reached by the actual schedule.
    A declined launch closes the prefix. -/
inductive Launches : List Key → Decisions → Prop where
  | empty : Launches keys []
  | denied : Launches (key::rest) [(key,false)]
  | granted (tail : Launches rest votes) : Launches (key::rest) ((key,true)::votes)

def denied : Decisions → Denials
  | [] => []
  | (key,false)::_ => [key]
  | (_,true)::rest => denied rest

def named (keys : Denials) (r : Rank) (vs : List Vote) :=
  vs.map (fun (q,ok) => (identify keys r q.decl.name,ok))

theorem remap : denied (named keys r vs) = skipped keys r (denialKey vs) := by
  induction vs with
  | nil => rfl
  | cons v tail ih =>
    obtain ⟨_,b⟩ := v
    cases b <;> first | rfl | exact ih

variable {plan : Order.Plan p} {keys : Denials}

private theorem uncons (h : eligible plan n q) (len : n ≤ keys.length) :
    keys.drop (keys.length - n) =
      identify keys plan.rank q.decl.name :: keys.drop (keys.length - (height plan q - 1)) := by
  obtain ⟨_,_,pos,rfl⟩ := h
  have lt : keys.length - height plan q < keys.length := by omega
  rw [List.drop_eq_getElem_cons lt]
  have eq : keys.length - (height plan q - 1) = keys.length - height plan q + 1 := by omega
  rw [eq]
  unfold identify
  change _ = keys[keys.length - height plan q]! :: _
  simp [lt]

theorem ordered (chain : Chain plan n vs) (size : n ≤ keys.length) :
    Launches (keys.drop (keys.length - n)) (named keys plan.rank vs) := by
  induction chain with
  | empty => exact .empty
  | declined ok =>
    rw [uncons ok size]
    exact .denied
  | issued ok _ ih =>
    rw [uncons ok size]
    have eq := ok.2.2.2
    exact .granted (ih (by omega))

theorem choice_mem (chain : Chain plan n vs) : denialKey vs ∈ options p := by
  cases hit : denialKey vs
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,(chain.location hit).1,rfl⟩)

end ViveProofs.Scheduling.Admission
