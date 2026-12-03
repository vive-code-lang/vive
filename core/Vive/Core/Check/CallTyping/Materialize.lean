-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Storage

/-! Trace an invocation through literal binding, placement of actuals,
    materialization of byte loans and publication of the call at its PC. -/
namespace Vive.Core.Check.CallTyping
open Elaboration Result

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
  obtain ⟨⟨key,spelled⟩,rest⟩ := target_selected run
  obtain ⟨f,read,rest⟩ := bind_ok rest
  obtain ⟨tokens,arity,rest⟩ := bind_ok rest
  obtain ⟨⟨firstB,bound⟩,first,rest⟩ := bind_ok rest
  have outer : Preserves b firstB := by
    apply forIn_inv first (fun st => Preserves b st.1) (.refl _)
    rintro ⟨token,formal⟩ _ ⟨st,n⟩ _ prior h
    dsimp only at h
    split at h
    · cases h; exact prior
    · obtain ⟨⟨lit,t⟩,val,h⟩ := bind_ok h
      obtain ⟨⟨places,name⟩,used,h⟩ := bind_ok h
      cases h
      exact prior.trans ((preserved_literal val).trans (preserved_actual used))
  have want := names_width arity
  have width : bound.size = f.args.length := by
    have len := counted (fun st : MProd Builder (Array (Option String)) => st.2.size) first (by
      rintro ⟨n,s⟩ ⟨st,ps⟩ _ hit
      dsimp only at hit
      repeat' first | obtain ⟨_,_,hit⟩ := bind_ok hit | split at hit | cases hit; exact ⟨_,rfl,by simp⟩)
    simpa [want] using len
  obtain ⟨ops,spelling,rest⟩ := bind_ok rest
  have current := ok.move outer
  have mapped : (bound.toList.zipIdx).mapM (spell (firstB.frame visible)) = .ok ops := spelling
  obtain ⟨size,pending⟩ := inputs mapped
  simp only [Array.length_toList,width] at size
  rw [current.1.frame] at pending
  obtain ⟨ts,_,rest⟩ := bind_ok rest
  obtain ⟨⟨xs,second,loans,drops,labels⟩,loop,rest⟩ := bind_ok rest
  let start : Work := ⟨#[],firstB,{},#[],#[]⟩
  have init : Working firstB start := ⟨rfl,rfl,.initial _⟩
  have done := fill (Working firstB) (fun st => st.2.1.slots.size) MProd.fst init pending size loop (by
    rintro op s pos ⟨args,work,descs,ds,ns⟩ step ⟨g,t,u⟩ valid h
    dsimp only at h g t u
    cases op with
    | discard =>
      try simp only at h
      split at h <;> try contradiction
      cases h
      exact ⟨_,_,rfl,⟨g,t,u.push _ rfl⟩,by simp,rfl,plain (by simp)⟩
    | place n i w =>
      have available := valid.1
      have located := valid.2
      have original : i < firstB.slots.size := by simpa [Homes.frame] using available.1
      have index : i < work.slots.size := Nat.lt_of_lt_of_le original u.temps.size
      try simp only at h
      split at h <;> try contradiction
      rename_i allowed
      split at h
      · cases h
        exact ⟨_,_,rfl,⟨g,t,u.push _ rfl⟩,by simp,rfl,plain (by simp)⟩
      split at h
      · let lease := descs.getD i work.slots.size
        have lower := u.temps.indices i work.slots.size u.temps.size
        have upper := u.le i
        split at h
        · cases h
          have lt : lease < work.slots.size + 1 := by dsimp [lease]; omega
          exact ⟨_,_,rfl,⟨g,t,(u.push _ rfl).record i lower (by simpa using lt)⟩,by simp,rfl,
            carry (by simpa using lt) available located allowed⟩
        · rename_i diff
          have lt : lease < work.slots.size := by
            dsimp only [lease]; simp only [beq_iff_eq] at diff; omega
          split at h <;> cases h
          · exact ⟨_,_,rfl,⟨g,t,u.upgrade _⟩,by simp,rfl,carry (by simpa using lt) available located allowed⟩
          · exact ⟨_,_,rfl,⟨g,t,u⟩,Nat.le_refl _,rfl,carry lt available located allowed⟩
      · cases h
        exact ⟨_,_,rfl,⟨g,t,u⟩,Nat.le_refl _,rfl,carry index available located allowed⟩)
  obtain ⟨st,_,args,eq,seq,in_⟩ := done
  change xs.toList = args at eq
  subst args
  obtain ⟨last,third,rest⟩ := bind_ok rest
  have annotated : last.originalArity = second.originalArity ∧
      Homes.frame last.slots = Homes.frame second.slots ∧ last.calls = second.calls := by
    apply forIn_inv third (fun x => x.originalArity = second.originalArity ∧
      Homes.frame x.slots = Homes.frame second.slots ∧ x.calls = second.calls) ⟨rfl,rfl,rfl⟩
    intro n _ work _ prev h
    split at h
    · obtain ⟨i,_,h⟩ := bind_ok h
      cases h
      exact ⟨prev.1,(Homes.updated work.slots i _).trans prev.2.1,prev.2.2⟩
    · cases h; exact prev
  have grown : Preserves firstB last := st.preserves.trans (unchanged annotated.1 annotated.2.1 annotated.2.2)
  obtain ⟨op,checked,final_⟩ := bind_ok rest
  let raw := finalFrame visible firstB last
  have cells : Homes.cells raw = Homes.frame last.slots := final_cells current.1 grown.1
  have limits : ∀ a ∈ xs.toList, Bounds (Homes.cells raw) a := by
    rw [cells,annotated.2.1]
    intro a m
    exact (in_ a m).bounds st.preserves.1.2 (by simp [Homes.frame])
  obtain ⟨origin,params⟩ := final_caller visible firstB last
  have issued : Issued p scope ms d visible (Homes.frame last.slots) op :=
    .mk read seq limits origin params (by simp [cells]) checked
  have good := current.move grown
  dsimp only at final_
  repeat' first
    | cases Except.ok.inj final_; exact holds good issued rfl rfl rfl
    | obtain ⟨_,_,final_⟩ := bind_ok final_
    | split at final_
    | contradiction

end Vive.Core.Check.CallTyping
