-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Registry

/-! A consuming case reconstructs each payload slot from its
    anchored lender, or introduces a live value in an ordinary slot. -/
namespace Vive.Core.Check.Flow.Product

open Typing (Env Roots HasOperands From issued fillGroup writeState)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat}

theorem owned_window (h : t.isLoan = false) : (t : Ty).isWindow = false := by cases t <;> first | contradiction | rfl

theorem Matched.isNamed (h : Matched c g) (found : (c.slot i).exactRoot? = some key) : (g.roots i).isSome := by
  simp [Env.roots,Typing.origins,←h.origins,exact_name found]

private theorem bare (no : (g.ty i).isLoan = false) (own : g.roots i = none) :
    .live = writeState g (.caseOf src tag ids false) i ∧ Supplied g s (.caseOf src tag ids false) i := by
  simp [writeState,Typing.writeRoots,no,own,Supplied,pure,Id.run]

private theorem lends (h : Matched c g) (named : g.roots src = some (.exact parent none))
    (kind : (g.ty i).isLoan ∨ (g.roots i).isSome) (hit : borrowState c.decl s i parent = .ok v) :
    v = writeState g (.caseOf src tag ids false) i ∧ Supplied g s (.caseOf src tag ids false) i := by
  have eq : v = issued g i (.exact parent none) := h.borrow hit
  rw [eq]
  cases type_ : (g.ty i).isLoan
  · obtain ⟨_,owner⟩ := Option.isSome_iff_exists.mp (kind.resolve_left (by simp [type_]))
    simp [writeState,Typing.writeRoots,type_,owner,Supplied,pure,Id.run,issued,owned_window type_]
  have valid : From g s i (.exact parent none) := h.sources hit
  simp [writeState,Typing.writeRoots,type_,named,Supplied,pure,Id.run,valid]

private theorem case_result (unique : src ∉ ids) :
    Typing.result g s (.caseOf src tag ids false) true = fillGroup (mark s src false) ids (writeState g (.caseOf src tag ids false)) := by
  rw [Typing.result_edits (by rfl),Typing.changes_caseOf]
  simp only [Bool.false_eq_true,if_false,Typing.apply_tail,Typing.group_apply]
  exact (Typing.group_comm (.inl unique)).symm

theorem Matched.case_out (h : Matched c g) (schema : Schema g)
    (roles : Typing.PairRoles g.records) (types : HasOperands g (.caseOf src tag ids false))
    (ran : transfer c pc blocked s (.caseOf src tag ids false) = .ok out) : Output g s (.caseOf src tag ids false) out := by
  let op : Op := .caseOf src tag ids false
  have bounds := Bounded.caseOf types
  have unnamed (i) (member : i ∈ ids) (no : (g.ty i).isLoan = false) (plain : ((g.ty i).scopeRoot? g.records).isSome = false) :
      g.roots i = none := by
    cases key : g.roots src
    · exact schema.direct_case roles types key i member
    have tagged := schema.tagged bounds types.1.2 (by simp [key])
    cases root : g.roots i <;> try rfl
    have some_ := tagged.child i member no (by simp [root])
    rw [plain] at some_
    contradiction
  dsimp only [transfer] at ran
  obtain ⟨_,action,done⟩ := bind_ok ran
  cases Except.ok.inj done
  obtain ⟨_,_,action⟩ := bind_ok action
  obtain ⟨_,_,action⟩ := bind_ok action
  obtain ⟨_,loop,done⟩ := bind_ok action
  cases Except.ok.inj done
  obtain ⟨post,all_⟩ := fill_write (w:=writeState g op) (P:= Supplied g s op) loop (by
    intro i hit old ack done
    simp only [h.ty,h.records.root] at done
    by_cases active : (g.ty i).isLoan || ((g.ty i).scopeRoot? g.records).isSome
    · simp only [if_pos active] at done
      have kind : (g.ty i).isLoan ∨ (g.roots i).isSome := by
        rcases Bool.or_eq_true_iff.mp active with loan | anchored
        · exact .inl loan
        obtain ⟨_,owner⟩ := Option.isSome_iff_exists.mp anchored
        obtain ⟨name,declared⟩ := h.single schema (bounds.2 i hit) owner
        exact .inr (h.isNamed declared)
      split at done <;> try contradiction
      rename_i name key
      obtain ⟨parent,found,done⟩ := bind_ok done
      have root := h.exact (h.slots _ ▸ key) found
      have action (v : SlotState) (read : borrowState c.decl s i parent = .ok v) (ok : ForInStep.yield (old.set! i v) = ack) :
          ack = .yield (old.setIfInBounds i (writeState g op i)) ∧ Supplied g s op i := by
        obtain ⟨value,supplies⟩ := lends (tag:=tag) (ids:=ids) h root kind read
        exact ⟨by rw [←ok,value]; rfl,supplies⟩
      repeat' first
        | exact action _ read (Except.ok.inj done)
        | obtain ⟨_,read,done⟩ := bind_ok done
        | split at done
        | contradiction
    simp only [if_neg active] at done
    obtain ⟨loan,plain⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr active)
    obtain ⟨val,supplies⟩ := bare (s:=s) (src:=src) (tag:=tag) (ids:=ids) loan (unnamed _ hit loan plain)
    exact ⟨by rw [←Except.ok.inj done,←val]; rfl,supplies⟩)
  constructor
  · rw [case_result (List.nodup_cons.mp types.1.1).1]
    exact congrArg (·,s) post
  exact field_sources all_ (xs:=[(src,.vacant)]) (by simp [op]) (by simp)

end Vive.Core.Check.Flow.Product
