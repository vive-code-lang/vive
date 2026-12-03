-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import ViveProofs.Exports.Emission

/-! Recover the complete public definition from a rendered host recipe. -/
namespace ViveProofs.ABI.Packages
open Vive.Core
open Vive.Compiler.Package (Recipe)

private theorem assembled (r : Recipe) (host : r.host) (emitted : Vive.Compiler.Package.render r = .ok product) :
    ∃ w, product.host? = some w ∧ w.code ∈ product.unit.definitions ∧
      r.inlineHost? = .ok product.inline? := by
  unfold Vive.Compiler.Package.render at emitted
  obtain ⟨⟨g,l⟩,_,emitted⟩ := Result.bind_ok emitted
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  unfold Vive.Compiler.Package.renderUnit at emitted
  simp only [host,if_true,pure_bind] at emitted
  split at emitted <;> split at emitted
  all_goals
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨w,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,embedded,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,rendered,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,last⟩ := Result.bind_ok emitted
    cases last
    have present := Exports.wrapper_included l rendered _ (List.mem_cons_self ..)
    exact ⟨w,rfl,present,embedded⟩

/-- A successful host emission includes the external wrapper as one
definition of the exact unit used to render the returned text. -/
theorem wrapper_included (r : Recipe) (host : r.host) (emitted : Vive.Compiler.Package.render r = .ok product)
    (adapter : product.host? = some w) : w.code ∈ product.unit.definitions := by
  obtain ⟨entry,present,member,_⟩ := assembled r host emitted
  cases Option.some.inj (present.symm.trans adapter)
  exact member

/-- When the public header contains an inline unit, that unit includes
the complete wrapper constructed for the selected symbol. -/
theorem embedded_included (r : Recipe) (host : r.host) (emitted : Vive.Compiler.Package.render r = .ok product)
    (header : product.inline? = some embedded) :
    embedded.symbol = r.roots.head!.2 ∧ embedded.wrapper.code ∈ embedded.unit.definitions := by
  obtain ⟨_,_,_,found⟩ := assembled r host emitted
  rw [header] at found
  by_cases empty : r.inlineBodies.isEmpty
  · simp [Recipe.inlineHost?,empty,pure,Except.pure] at found
  simp only [Recipe.inlineHost?,if_neg empty,pure_bind] at found
  obtain ⟨⟨_,l⟩,_,found⟩ := Result.bind_ok found
  obtain ⟨_,_,found⟩ := Result.bind_ok found
  obtain ⟨_,_,found⟩ := Result.bind_ok found
  obtain ⟨_,rendered,last⟩ := Result.bind_ok found
  cases last
  have present := Exports.rendered_wrapper l rendered (List.mem_cons_self ..)
  exact ⟨rfl,present⟩

end ViveProofs.ABI.Packages
