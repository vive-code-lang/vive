-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Outputs

/-! A field list inherits the state of each written field and any
    required loan coverage from an actual source loop. -/
namespace Vive.Core.Check.Flow.Product

open Typing (Env Roots HasOperands From issued fillGroup writeState)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat}

def Supplied (g : Env) (s : Live) (op : Op) (i : Nat) :=
  ∀ root ∈ (Typing.writeRoots g op i).toList, From g s i root

theorem field_sources (all_ : ∀ i ∈ ids, Supplied g s op i)
    (shape : Typing.changes op (fun _ => .live) .vacant = Typing.group ids (fun _ => .live) ++ xs)
    (other : ∀ i, (i,SlotState.live) ∉ xs) : AccessFacts.Sources g s op := by
  rintro ⟨role,i⟩ mem write
  cases role <;> try contradiction
  have seen : (i,SlotState.live) ∈ Typing.changes op (fun _ => .live) .vacant := by
    rw [Typing.changes_roles,List.mem_filterMap]
    exact ⟨(.write,i),mem,rfl⟩
  rw [shape,List.mem_append] at seen
  have known := seen.resolve_right (other i)
  have here : i ∈ ids := by simpa [Typing.group] using known
  exact all_ _ here

theorem lend_fields (h : Parents c g) (out_ :
    ids.foldlM (fun (next : Live) i => do return next.set! i (← borrowState c.decl s i parent)) base = .ok out) :
    out = fillGroup base ids (fun i => issued g i (.exact parent none)) ∧
      ∀ i ∈ ids, From g s i (.exact parent none) := by
  induction ids generalizing base with
  | nil => exact ⟨(Except.ok.inj out_).symm,by simp⟩
  | cons i tail ih =>
    rw [List.foldlM_cons] at out_
    obtain ⟨next,built,out_⟩ := bind_ok out_
    obtain ⟨val,borrow,done⟩ := bind_ok built
    have use_ : val = issued g i (.exact parent none) := h.borrow borrow
    cases Except.ok.inj done
    rw [use_] at out_
    obtain ⟨post,props⟩ := ih out_
    exact ⟨post,List.forall_mem_cons.mpr ⟨h.sources borrow,props⟩⟩

theorem Matched.inspect_out (h : Matched c g) (ran : transfer c pc blocked s (.caseOf src tag ids true) = .ok out) :
    Output g s (.caseOf src tag ids true) out := by
  dsimp only [transfer] at ran
  obtain ⟨_,action,done⟩ := bind_ok ran
  cases Except.ok.inj done
  obtain ⟨_,_,action⟩ := bind_ok action
  obtain ⟨_,_,action⟩ := bind_ok action
  obtain ⟨post,each_⟩ := lend_fields h.toParents action
  constructor
  · rw [Typing.result_edits (by rfl),Typing.changes_caseOf]
    simp only [if_true,List.append_nil,Typing.group_apply]
    exact congrArg (·,s) post
  refine field_sources (ids:=ids) (xs:=[]) ?_ (by simp) (by simp)
  intro i hit
  simpa [Supplied,Typing.writeRoots,Typing.loanSource] using each_ i hit

theorem fill_write {w : Nat → SlotState} {P : Nat → Prop}
    {step : Nat → Live → Result (ForInStep Live)} {base out : Live}
    (ran : forIn ids base step = .ok out)
    (rule : ∀ i ∈ ids, ∀ old ack, step i old = .ok ack → ack = .yield (old.setIfInBounds i (w i)) ∧ P i) :
    out = fillGroup base ids w ∧ ∀ i ∈ ids, P i := by
  induction ids generalizing base with
  | nil => exact ⟨(Except.ok.inj ran).symm,by simp⟩
  | cons i tail ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨action,one,ran⟩ := bind_ok ran
    obtain ⟨rfl,hit⟩ := rule i (by simp) _ _ one
    obtain ⟨post,more⟩ := ih ran (fun i hi => rule i (List.mem_cons_of_mem _ hi))
    exact ⟨post,List.forall_mem_cons.mpr ⟨hit,more⟩⟩

end Vive.Core.Check.Flow.Product
