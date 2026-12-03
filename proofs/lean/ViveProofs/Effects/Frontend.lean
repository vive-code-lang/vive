-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Pipeline

/-! The effect check for a graph of ordinary value modules uses the original
    linked exports, including the declarations in dependencies. -/
namespace ViveProofs.Effects
open Vive.Surface

open Vive.Core.Result (bind_ok)

theorem frontend (ok : Frontend.admit graph provider options = .ok front)
    (ordinary : front.operations = none) :
    ∃ expanded linked, linkGraph {graph with modules := expanded} provider.isSome = .ok linked ∧
      Admits linked.units {} linked.publicDeclarations front.checked := by
  unfold Frontend.admit at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨ops,_,ok⟩ := bind_ok ok
  cases ops with
  | some _ => cases Except.ok.inj ok; contradiction
  | none =>
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨expanded,_,ok⟩ := bind_ok ok
    obtain ⟨linked,found,ok⟩ := bind_ok ok
    obtain ⟨single,_,ok⟩ := bind_ok ok
    obtain ⟨p,checked,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    dsimp only at ok
    split at ok <;>
      obtain ⟨_,_,ok⟩ := bind_ok ok <;>
      cases Except.ok.inj ok <;>
      exact ⟨expanded,linked,by simpa using found,pipeline checked⟩

end ViveProofs.Effects
