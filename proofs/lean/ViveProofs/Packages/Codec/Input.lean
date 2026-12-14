-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Provider
import ViveProofs.Packages.BodyGrants
import Vive.Compiler.Package.Link

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

open Vive.Compiler.Package (Recipe LinkRequest render)
private theorem sigs (r : Recipe) : SSA.signatures ((recipe r).bodies.map (·.decl)) = SSA.signatures (r.bodies.map (·.decl)) := by
  unfold recipe SSA.signatures
  simp only [List.foldl_map,List.isEmpty_iff_length_eq_zero,List.length_map]
  rfl

private theorem inputs (r : Recipe) : BodyGrants.image (recipe r) = graph (BodyGrants.image r) := by
  unfold BodyGrants.image
  rw [sigs]
  simp [recipe,graph,List.map_map,Function.comp_def,open_body]

theorem native_input (r : Recipe) :
    (fromJson? (toJson r)).map (fun x => ByteLiterals.intern (BodyGrants.image x)) =
      .ok (graph (ByteLiterals.intern (BodyGrants.image r))) := by
  rw [read_recipe r]
  simp only [Except.map,inputs,relocated]

/-- The source graph handed to native lowering has the same checked
    execution after the first archive round trip. -/
theorem prepared (r : Recipe) (original : r.prepare naming = .ok (p,l)) (read : fromJson? (toJson r) = .ok (copy : Recipe))
    (restored : copy.prepare naming = .ok (q,k)) : q = graph p := by
  rw [BodyGrants.input original,BodyGrants.input restored]
  have eq := native_input r
  rw [read] at eq
  exact Except.ok.inj eq

theorem compile_same (r : LinkRequest) (input : Serialized us) : (reopen us >>= r.compile) = r.compile us := by
  rw [reopen_eq input]; rfl

theorem render_same (ok : fromJson? input = .ok (r : Recipe)) : (fromJson? (toJson r) >>= render) = render r := by
  rw [read_native ok]; rfl

end ViveProofs.Packages.Codec
