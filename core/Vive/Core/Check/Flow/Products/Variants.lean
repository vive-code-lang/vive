-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Mutable
import Vive.Core.Typing.Construction

/-! Injecting an anchored variant preserves its named parent and the
    sole-access condition when that parent is a mutable byte descriptor. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat}

def CaseFields (c : TransferScope) (s : Live) (ids : List Nat) (root : Nat) :=
  ∀ i ∈ ids, ((c.slot i).ty.scopeRoot? c.program.records).isSome → s[i]? = some (.borrowed root)

theorem source_inject (named : (c.slot dst).exactRoot? = some key)
    (ran : transfer c pc held s (.inject dst tag ids) = .ok out) :
    ∃ parent, slotIndex c.decl key = .ok parent ∧
      requireParent c (moveFields s dst ids) dst parent false = .ok () ∧
      CaseFields c s ids parent ∧ checkPayloads c s parent ids "variant" = .ok () ∧
      out.1 = (moveFields s dst ids).setIfInBounds dst (.borrowed parent) := by
  dsimp only [transfer] at ran
  obtain ⟨_,action,done⟩ := bind_ok ran
  obtain ⟨_,_,action⟩ := bind_ok action
  obtain ⟨_,_,action⟩ := bind_ok action
  rw [named] at action
  obtain ⟨parent,loc,action⟩ := bind_ok action
  obtain ⟨_,guard_,action⟩ := bind_ok action
  obtain ⟨_,pass,action⟩ := bind_ok action
  obtain ⟨_,payload,action⟩ := bind_ok action
  cases Except.ok.inj action
  cases Except.ok.inj done
  refine ⟨parent,loc,guard_,?_,payload,rfl⟩
  refine each (p := fun i => ((c.slot i).ty.scopeRoot? c.program.records).isSome → s[i]? = some (.borrowed parent)) pass ?_
  intro i old response run
  split at run
  · obtain ⟨_,check,run⟩ := bind_ok run
    cases run
    exact ⟨⟨_,rfl⟩,fun _ => state (ScopedRecords.checkSource_ok.mp check)⟩
  cases run
  exact ⟨⟨_,rfl⟩,fun _ => by contradiction⟩

theorem Matched.single (h : Matched c g) (schema : Schema g) (bound : i < g.slots.size)
    (found : (g.ty i).scopeRoot? g.records = some root) : ∃ key, (c.slot i).exactRoot? = some key := by
  have single := Typing.Anchors.single schema.anchors found
  have valid := (schema.signature.declared bound).2
  unfold Env.ty at single
  simp only [Typing.RootsMatch,single] at valid
  obtain ⟨n,ok,_⟩ := valid
  exact ⟨n,by simpa [Slot.exactRoot?,h.origins] using ok⟩

private theorem produced (root : g.roots dst = some (.exact j none)) :
    Typing.result g s (.inject dst tag ids) true = (moveFields s dst ids).setIfInBounds dst (.borrowed j) := by
  rw [←injected (g:=g) (tag:=tag),Typing.result_edits (by rfl),Typing.changes_inject,Typing.apply_tail]
  dsimp only [Typing.writeState,Typing.writeRoots,Typing.loanSource,Id.run,pure]
  simp [root]

theorem Matched.mutableInjection (h : Matched c g) (schema : Schema g)
    (types : Typing.HasOperands g (.inject dst tag ids)) (ran : transfer c pc held s (.inject dst tag ids) = .ok out)
    (mutable_ : (g.ty dst).mutablePosition g.records) :
    ∃ j, g.roots dst = some (.exact j none) ∧ out.1 = Typing.result g s (.inject dst tag ids) true ∧
      ScopedRecords.canPackMutable (out.1.setIfInBounds dst .vacant) g.slot dst j := by
  cases anchor : (g.ty dst).scopeRoot? g.records
  · simp [Ty.mutablePosition,anchor] at mutable_
  obtain ⟨key,raw⟩ := h.single schema (Bounded.inject types).1 anchor
  obtain ⟨parent,loc,guard_,_,_,post⟩ := source_inject raw ran
  have issued : declaredLoan c.decl (.exact key ()) = .ok (.exact parent none) := by
    simp [declaredLoan,LoanOrigin.mapM,loc,pure,bind,Except.bind,Except.pure]
  have root := h.named _ _ _ (exact_name raw) issued
  have result_ := post.trans (produced (tag := tag) root).symm
  refine ⟨parent,root,result_,?_⟩
  have permit := ((parent_ok guard_).2 (by rw [Ty.mutablePosition,h.ty,h.records.root]; exact mutable_)).resolve_left (by decide)
  rw [result_,injected]
  exact h.allows (exact_name raw) issued permit

theorem Matched.injectMutable (h : Matched c g) (schema : Schema g)
    (types : Typing.HasOperands g (.inject dst tag ids)) (ran : transfer c pc held s (.inject dst tag ids) = .ok out)
    (mutable_ : (g.ty dst).mutablePosition g.records) (named : src ∈ (g.roots dst).toList) :
    ScopedRecords.canPackMutable ((Typing.result g s (.inject dst tag ids) true).setIfInBounds dst .vacant) g.slot dst src.first := by
  obtain ⟨_,origin,result_,ok⟩ := h.mutableInjection schema types ran mutable_
  cases Option.some.inj ((Option.mem_toList.mp named).symm.trans origin)
  rw [←result_]
  exact ok

/-- The row issued by the producer has one mutable position on its parent.
    Every other position in that row is independent of the same parent. -/
theorem Matched.injectExclusive (h : Matched c g) (schema : Schema g)
    (types : Typing.HasOperands g (.inject dst tag ids)) (ran : transfer c pc held s (.inject dst tag ids) = .ok out)
    (mutable_ : (g.ty dst).mutablePosition g.records) :
    ∃ j, g.roots dst = some (.exact j none) ∧ Typing.SolePosition g out.1 dst j := by
  obtain ⟨j,origin,_,permit⟩ := h.mutableInjection schema types ran mutable_
  exact ⟨j,origin,Typing.exclusive_constructor permit⟩

end Vive.Core.Check.Flow.Product
