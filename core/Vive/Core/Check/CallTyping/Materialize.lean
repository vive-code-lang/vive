-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Storage

/-! Trace an invocation through literal binding, placement of actuals,
    materialization of view loans and publication of the call at its PC. -/
namespace Vive.Core.Check.CallTyping
open Elaboration Result

private theorem projected (pos : Positioned i (j,w)) (h : Bounds slots (k,w)) :
    Positioned i (k,projection w stride) ∧ Bounds slots (k,projection w stride) := by
  cases w <;> simpa [Positioned,Bounds,projection] using And.intro pos h

/-- Placement sets the element stride and may change the base. Both
    coordinates were already checked in the smaller frame. -/
private theorem placed (p : Materialization.Placement base.length final_.length op x)
    (valid : Pending base i op) (pref : base <+: final_) : Positioned i x ∧ Bounds final_ x := by
  cases p with
  | direct => exact projected valid.2 (valid.1.extend pref)
  | whole _ hi => exact ⟨by simp [Positioned],hi,by simp⟩
  | loan _ hi => exact projected valid.2 ⟨hi,(valid.1.extend pref).2⟩

private theorem checked (ins : Inputs base pos ops) (pref : base <+: final_)
    (layout : Materialization.Layout base.length final_.length (ops.zip fs) xs) :
    Order pos xs ∧ ∀ x ∈ xs, Bounds final_ x := by
  induction ins generalizing fs xs with
  | nil => cases layout; exact ⟨.nil,by simp⟩
  | cons hold later ih =>
    cases fs with
    | nil => cases layout; exact ⟨.nil,by simp⟩
    | cons f fs =>
      cases layout with
      | cons one more =>
        obtain ⟨at_,bounded⟩ := placed one hold pref
        obtain ⟨seq,all⟩ := ih more
        exact ⟨.cons at_ seq,List.forall_mem_cons.mpr ⟨bounded,all⟩⟩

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
  simp only [Frames.operands,Frames.actual_eq,Array.toList_mapIdxM,Analysis.Indexed.mapIdxM_list] at spelling
  have mapped : (bound.toList.zipIdx).mapM (spell (firstB.frame visible)) = .ok ops := spelling
  have pending := inputs mapped
  rw [current.1.frame] at pending
  obtain ⟨ts,_,rest⟩ := bind_ok rest
  obtain ⟨filled,loop,rest⟩ := bind_ok rest
  obtain ⟨frame,layout⟩ := Materialization.layout loop
  have st := Preserves.materialized frame
  obtain ⟨seq,in_⟩ := checked pending st.1.2 (by simpa [Homes.frame] using layout)
  obtain ⟨last,third,rest⟩ := bind_ok rest
  have annotated : last.originalArity = filled.builder.originalArity ∧
      Homes.frame last.slots = Homes.frame filled.builder.slots ∧ last.calls = filled.builder.calls := by
    apply rebindResults_keeps third (fun x => x.originalArity = filled.builder.originalArity ∧
      Homes.frame x.slots = Homes.frame filled.builder.slots ∧ x.calls = filled.builder.calls) ⟨rfl,rfl,rfl⟩
    exact fun st i origins prior => ⟨prior.1,(Homes.updated st.slots i origins).trans prior.2.1,prior.2.2⟩
  have grown : Preserves firstB last := st.trans (unchanged annotated.1 annotated.2.1 annotated.2.2)
  obtain ⟨op,checked,final_⟩ := bind_ok rest
  rw [Frames.read_eq] at checked
  let raw := last.frame visible
  have cells : Homes.cells raw = Homes.frame last.slots := (current.1.extend grown.1).frame
  have limits : ∀ a ∈ filled.actuals.toList, Bounds (Homes.cells raw) a := by
    rw [cells,annotated.2.1]
    exact in_
  obtain ⟨origin,params⟩ := last.frame_header visible
  have issued : Issued p scope ms d visible (Homes.frame last.slots) op :=
    .mk (of_mapError read) seq limits origin params (by simp [cells]) checked
  have good := current.move grown
  cases Except.ok.inj final_
  exact holds good issued rfl rfl rfl

end Vive.Core.Check.CallTyping
