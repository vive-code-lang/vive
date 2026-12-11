-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Homes
import Vive.Core.Check.Elaboration.Materialization

/-! Operand evaluation issues typed product homes before materializing
    temporary call slots. The table of shared descriptors addresses
    only the temporary suffix. -/
namespace Vive.Core.Check.Homes
open Result Elaboration

theorem materialized (ok : Materialization.Suffix base now m) : Appends rs origin (frame base) (frame now) plan plan := by
  obtain ⟨xs,eq,no⟩ := ok.shape
  simp only [frame,eq,List.map_append]
  exact .plain _ _ (List.forall_mem_map.mpr no)

theorem updated (xs : Array Slot) (n) (v) :
    frame (xs.modify n fun s => {s with origins := v}) = frame xs :=
  SlotNames.projected_modify xs n _ cell (fun _ => rfl)

theorem call (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) :
    Appends p.records d.layoutSite (frame b.slots) (frame out.slots) b.plan out.plan := by
  unfold prepareCall at hit
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨⟨key,spelled⟩,_,rest⟩ := Result.bind_ok hit
  obtain ⟨callee,_,rest⟩ := bind_ok rest
  obtain ⟨tokens,_,rest⟩ := bind_ok rest
  obtain ⟨⟨firstB,bounds⟩,first,rest⟩ := bind_ok rest
  let ready (next : Builder) := Appends p.records d.layoutSite (frame b.slots) (frame next.slots) b.plan next.plan
  have left : ready firstB := by
    apply bindNames_keeps first ready (.refl _)
    exact fun prior used place => prior.trans ((literal used).trans (actual place))
  obtain ⟨ops,_,rest⟩ := bind_ok rest
  obtain ⟨types,_,rest⟩ := bind_ok rest
  obtain ⟨filled,second,rest⟩ := bind_ok rest
  have inner := (Materialization.layout second).1
  obtain ⟨finalB,third,rest⟩ := bind_ok rest
  have same : frame finalB.slots = frame filled.builder.slots ∧ finalB.plan = filled.builder.plan := by
    apply rebindResults_keeps third (fun st => frame st.slots = frame filled.builder.slots ∧ st.plan = filled.builder.plan) ⟨rfl,rfl⟩
    exact fun st i origins prior => ⟨(updated st.slots i origins).trans prior.1,prior.2⟩
  have final : ready finalB := by
    unfold ready
    rw [same.1,same.2,inner.plan]
    exact left.trans (materialized inner.slots)
  obtain ⟨op,_,done⟩ := bind_ok rest
  cases Except.ok.inj done
  exact final

end Vive.Core.Check.Homes
