-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Pack

/-! Sole access to a mutable position survives frame allocation. The
    name of its parent follows from the same source lookup as its index. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat}

private theorem nameAt {slots : List Slot} (idx : i = (slots.map (·.name)).idxOf name)
    (bound : i < slots.length) : slots.toArray[i]!.name = name := by
  subst i
  induction slots with
  | nil => contradiction
  | cons head tail ih =>
    by_cases eq : head.name = name
    · simp [eq]
    have no : (head.name == name) = false := by simp [eq]
    simp [List.idxOf_cons,no] at bound ⊢
    simpa [bound] using ih bound

private theorem first {ns : LoanOrigin String Unit} (found : declaredLoan d ns = .ok v) :
    slotIndex d ns.first = .ok v.first := by
  cases ns <;> simp only [declaredLoan,LoanOrigin.mapM] at found
  all_goals
    obtain ⟨i,pos,found⟩ := bind_ok found
    repeat' first
      | (cases Except.ok.inj found; exact pos)
      | obtain ⟨_,_,found⟩ := bind_ok found

theorem Matched.parentName (h : Matched c g) (named : (c.slot i).origins = some ns)
    (found : declaredLoan c.decl ns = .ok v) : (c.slot v.first).name = (g.slot v.first).name := by
  obtain ⟨mem,idx⟩ := (slotIndex_iff _ _ _).mp (first found)
  have bound : v.first < c.decl.slots.length := by rw [idx]; simpa using List.idxOf_lt_length mem
  have other := h.named i _ _ named found
  simp only [Env.roots,Typing.origins,← h.origins,named,Option.map_some,Option.some.injEq] at other
  have index : v.first = (g.caller.slots.map (·.name)).idxOf ns.first := by
    cases Option.some.inj other; cases ns <;> rfl
  have here : v.first < g.caller.slots.length := by
    have size := h.width; rw [h.indexed,List.size_toArray] at size; omega
  have out := nameAt index here
  rw [h.slots,←indexedSlot,nameAt idx bound]
  simpa [Env.slot,h.indexed,here] using out.symm

private theorem cleared (e : Typing.changes op (Typing.writeState g op) (Typing.takeState g s op) =
      Typing.group ids (fun _ => .vacant) ++ [(a,Typing.writeState g op a)]) (regular : Typing.edits op) :
    (Typing.result g s op true).setIfInBounds a .vacant = moveFields s a ids := by
  rw [Typing.result_edits regular,e,Typing.apply_tail,Typing.group_apply]
  unfold moveFields
  rw [fill_mark]
  change _ = Typing.fillGroup (s.setIfInBounds a .vacant) ids (fun _ => .vacant)
  rw [Typing.group_comm (w := fun _ => .vacant) (v := .vacant) (.inr rfl)]
  simp

private theorem packed : (Typing.result g s (.pack a ids) true).setIfInBounds a .vacant = moveFields s a ids :=
  cleared (by rw [Typing.changes_pack]; rfl) (by rfl)

theorem injected : (Typing.result g s (.inject a tag ids) true).setIfInBounds a .vacant = moveFields s a ids :=
  cleared (by rw [Typing.changes_inject]; rfl) (by rfl)

theorem Matched.allows (h : Matched c g) (raw : (c.slot dst).origins = some ns)
    (issued : declaredLoan c.decl ns = .ok src) (use_ : ScopedRecords.canPackMutable s c.slot dst src.first) :
    ScopedRecords.canPackMutable s g.slot dst src.first := by
  simp only [ScopedRecords.canPackMutable,h.live,h.ty,Slot.exactRoot?,h.origins,h.parentName raw issued] at use_
  exact use_

private theorem partition {a : Nat} (h : s[a]! matches .partitioned ..) : (s[a]? matches some (.partitioned ..)) := by
  cases eq : s[a]? <;> simp only [getElem!_def,eq] at h
  · contradiction
  rename_i val
  cases val <;> first | contradiction | rfl

theorem Matched.pack (h : Matched c g) (schema : Schema g)
    (types : Typing.HasOperands g (.pack dst ids)) (ran : transfer c pc held s (.pack dst ids) = .ok out) :
    Typing.Obligations g s (.pack dst ids) := by
  refine ⟨h.packProduct schema types ran,fun mutable_ => ?_⟩
  by_cases already : Typing.partitioned g (.pack dst ids) ∧ (s[dst]? matches some (.partitioned ..))
  · exact .inl already
  right
  intro src member
  obtain ⟨ns,raw⟩ := h.namedAt member
  obtain ⟨roots,issued,_,valid,_⟩ := source_pack raw ran
  cases Option.some.inj ((Option.mem_toList.mp member).symm.trans (h.named _ _ _ raw issued))
  have use_ := valid (by rw [h.ty,h.records.root]; exact eq_of_beq mutable_)
  rcases use_ with ⟨home,p⟩ | use_
  · rw [h.places] at home
    exact False.elim (already ⟨home,partition p⟩)
  rw [packed]
  exact h.allows raw issued use_

end Vive.Core.Check.Flow.Product
