-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import ViveProofs.Exports.Emission

/-! Recover the complete public definition from a rendered host recipe. -/
namespace ViveProofs.ABI.Packages
open Vive.Core
open Vive.Compiler.Package (Recipe)

/-- A successful package host emission includes the prepared wrapper
as one definition of the exact unit used to render the returned text. -/
theorem wrapper_included (r : Recipe) (host : r.host) (emitted : Vive.Compiler.Package.render r = .ok product)
    (adapter : product.host? = some w) : w.code ∈ product.unit.definitions := by
  unfold Vive.Compiler.Package.render at emitted
  simp only [host,if_true,pure_bind] at emitted
  obtain ⟨⟨g,l⟩,_,emitted⟩ := Result.bind_ok emitted
  split at emitted <;> split at emitted
  all_goals
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,rendered,emitted⟩ := Result.bind_ok emitted
    obtain ⟨_,_,last⟩ := Result.bind_ok emitted
    cases last
    cases Option.some.inj adapter
    have present := Exports.rendered_wrapper l rendered (List.mem_cons_self ..)
    exact present

end ViveProofs.ABI.Packages
