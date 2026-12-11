-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Arguments
import Vive.Core.Check.CallTyping.Storage

/-! Trace an invocation through literal binding, placement of actuals,
    materialization of view loans and publication of the call at its PC. -/
namespace Vive.Core.Check.CallTyping
open Elaboration Result

private theorem reused (ok : Suffix base now m) (h : ¬ (m.getD k now.size == now.size) = true) :
    m.getD k now.size < now.size := by
  have := ok.le k
  simp only [beq_iff_eq] at h
  omega

private theorem unchanged {b c : Builder} (g : c.originalArity = b.originalArity)
    (same : Homes.frame c.slots = Homes.frame b.slots) (h : c.calls = b.calls) : Preserves b c :=
  ⟨⟨g,by simp [same]⟩,h⟩

private theorem holds (ok : Ready p scope methods d visible before)
    (call : Issued p scope methods d visible (Homes.frame before.slots) op)
    (bound : after.calls = before.calls.insert pc (op,edge)) (slots : after.slots = before.slots)
    (base : after.originalArity = before.originalArity) : Ready p scope methods d visible after := by
  unfold Ready At
  rw [bound,slots,base]
  exact ⟨ok.1,ok.2.put call⟩

set_option maxHeartbeats 1000000 in
theorem materialize (ok : Ready p scope ms d visible b)
    (run : prepareCall p scope ms d visible b site pc inv names = .ok out) : Ready p scope ms d visible out := by
  unfold prepareCall at run
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨⟨key,spelled⟩,_,rest⟩ := Result.bind_ok run
  obtain ⟨f,read,rest⟩ := bind_ok rest
  obtain ⟨tokens,arity,rest⟩ := bind_ok rest
  obtain ⟨⟨firstB,bound⟩,first,rest⟩ := bind_ok rest
  have outer : Preserves b firstB := by
    apply bindNames_keeps first (Preserves b) (.refl _)
    exact fun prior used place => prior.trans ((preserved_literal used).trans (preserved_actual place))
  obtain ⟨ops,spelling,rest⟩ := bind_ok rest
  have current := ok.move outer
  simp only [Frames.scope_eq] at spelling
  have mapped : (bound.toList.zipIdx).mapM (spell (firstB.frame visible)) = .ok ops := spelling
  have pending := inputs mapped
  rw [current.1.frame] at pending
  obtain ⟨ts,_,rest⟩ := bind_ok rest
  obtain ⟨filled,loop,rest⟩ := bind_ok rest
  simp only [materializeArgs,bind_pure] at loop
  let start : CallArgs := {builder := firstB}
  have init : Working firstB start := ⟨rfl,rfl,.initial _⟩
  have done := fill (Working firstB) (fun st => st.builder.slots.size) CallArgs.actuals init pending loop (by
    rintro op s pos args step ⟨g,t,u⟩ valid h
    dsimp only [CallArgs.push] at h g t u
    cases op with
    | discard =>
      try simp only at h
      split at h <;> try contradiction
      cases h
      exact ⟨_,_,rfl,⟨g,t,u.push _ rfl⟩,by simp [Builder.push,PlaceOperands.Builder.push],rfl,plain (by simp [Builder.push,PlaceOperands.Builder.push])⟩
    | place n i w =>
      have available := valid.1
      have located := valid.2
      have original : i < firstB.slots.size := by simpa [Homes.frame] using available.1
      have index : i < args.builder.slots.size := Nat.lt_of_lt_of_le original u.temps.size
      try simp only at h
      split at h
      · cases h
        exact ⟨_,_,rfl,⟨g,t,u.push _ rfl⟩,by simp [Builder.push,PlaceOperands.Builder.push],rfl,plain (by simp [Builder.push,PlaceOperands.Builder.push])⟩
      split at h
      · split at h
        · contradiction
        cases h
        refine ⟨_,_,rfl,⟨g,t,?_⟩,?_,rfl,plain ?_⟩
        · apply Suffix.push _ _ rfl
          split <;> first | exact u | exact u.push _ rfl
        · dsimp only
          rw [Array.size_push]
          split <;> simp [PlaceOperands.Builder.lend,PlaceOperands.Builder.push] <;> omega
        · simp
      split at h
      · split at h
        · contradiction
        split at h
        · rename_i fresh
          cases h
          have lt := Nat.lt_succ_of_le (Nat.le_of_eq (eq_of_beq fresh))
          exact ⟨_,_,rfl,⟨g,t,(u.push _ rfl).record _ (u.temps.indices _ _ u.temps.size) (by simpa using lt)⟩,
            by simp [Builder.modify,PlaceOperands.Builder.lend,PlaceOperands.Builder.push],rfl,carry (by simpa [Builder.modify,PlaceOperands.Builder.lend,PlaceOperands.Builder.push] using lt) available located⟩
        · rename_i diff
          have lt := reused u diff
          split at h <;> cases h
          · exact ⟨_,_,rfl,⟨g,t,u.upgrade _⟩,by simp [Builder.modify,PlaceOperands.Builder.lend,PlaceOperands.Builder.push],rfl,carry (by simpa [Builder.modify,PlaceOperands.Builder.lend,PlaceOperands.Builder.push] using lt) available located⟩
          · exact ⟨_,_,rfl,⟨g,t,u⟩,Nat.le_refl _,rfl,carry lt available located⟩
      · cases h
        exact ⟨_,_,rfl,⟨g,t,u⟩,Nat.le_refl _,rfl,carry index available located⟩)
  obtain ⟨st,_,args,eq,seq,in_⟩ := done
  change filled.actuals.toList = args at eq
  subst args
  obtain ⟨last,third,rest⟩ := bind_ok rest
  have annotated : last.originalArity = filled.builder.originalArity ∧
      Homes.frame last.slots = Homes.frame filled.builder.slots ∧ last.calls = filled.builder.calls := by
    apply rebindResults_keeps third (fun x => x.originalArity = filled.builder.originalArity ∧
      Homes.frame x.slots = Homes.frame filled.builder.slots ∧ x.calls = filled.builder.calls) ⟨rfl,rfl,rfl⟩
    exact fun st i origins prior => ⟨prior.1,(Homes.updated st.slots i origins).trans prior.2.1,prior.2.2⟩
  have grown : Preserves firstB last := st.preserves.trans (unchanged annotated.1 annotated.2.1 annotated.2.2)
  obtain ⟨op,checked,final_⟩ := bind_ok rest
  rw [resolveCall_direct] at checked
  let raw := finalFrame visible firstB last
  have cells : Homes.cells raw = Homes.frame last.slots := final_cells current.1 grown.1
  have limits : ∀ a ∈ filled.actuals.toList, Bounds (Homes.cells raw) a := by
    rw [cells,annotated.2.1]
    intro a m
    exact (in_ a m).bounds st.preserves.1.2 (by simp [Homes.frame])
  obtain ⟨origin,params⟩ := final_caller visible firstB last
  have issued : Issued p scope ms d visible (Homes.frame last.slots) op :=
    .mk (of_mapError read) seq limits origin params (by simp [cells]) checked
  have good := current.move grown
  cases Except.ok.inj final_
  exact holds good issued rfl rfl rfl

end Vive.Core.Check.CallTyping
