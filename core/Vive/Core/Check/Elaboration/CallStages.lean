-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Calls
import Vive.Core.Result.Lists

/-! Frame properties shared by the admission and source correspondence proofs. -/
namespace Vive.Core.Check.Elaboration
open Result

theorem bindNames_keeps (hit : bindNames rs d visible callee site b tokens = .ok (last,names))
    (inv : Builder → Prop) (initial : inv b)
    (step : ∀ {before lit : Builder} {token root formal copy placed name},
      inv before → before.literal d site token = .ok (lit,root) →
      PlaceOperands.actual rs d site lit.toBuilder root (some formal) copy = .ok (placed,name) →
      inv {lit with toBuilder := placed}) : inv last := by
  simp only [bindNames,bind_pure] at hit
  apply forIn_inv hit (fun st => inv st.1) initial
  rintro ⟨token,formal⟩ _ st _ prior ok
  dsimp only at ok
  split at ok
  · cases Except.ok.inj ok; exact prior
  · obtain ⟨⟨lit,value⟩,used,ok⟩ := bind_ok ok
    obtain ⟨⟨places,n⟩,place,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact step prior used place

theorem rebindResults_keeps {args : CallArgs}
    (hit : args.rebindResults tokens matches_ = .ok last)
    (inv : Builder → Prop) (initial : inv args.builder)
    (step : ∀ b i origins, inv b → inv (b.modify i (fun s => {s with origins}) (fun _ => rfl))) :
    inv last := by
  simp only [CallArgs.rebindResults,bind_pure] at hit
  split at hit
  · cases Except.ok.inj hit; exact initial
  apply forIn_inv hit inv initial
  intro n _ b _ prior ok
  split at ok
  · obtain ⟨i,_,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact step _ _ _ prior
  · cases Except.ok.inj ok; exact prior

end Vive.Core.Check.Elaboration
