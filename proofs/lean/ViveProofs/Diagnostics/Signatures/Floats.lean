-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin
import Vive.Core.FloatFamilyProof

/-! Each float width keeps the source location and the lexical contents of every row. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

private theorem header (ok : floatImplementations scope d = .ok ds) (member : out ∈ ds) : Clone.Header d out := by
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
  exact ⟨rfl,rfl,rfl⟩

private theorem atWidth (ok : FloatFamilies.lineAtWidth args t w line = .ok out) : lexical line = lexical out := by
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  rfl

private theorem rows {d out : Proc}
    (same : d.body.toList.map (FloatFamilies.lineAtWidth d.params t w) = out.body.toList.map Except.ok) :
    SourceRows.All (Positioned d) out.body := by
  intro row at_
  obtain ⟨pc,hit⟩ := Array.mem_iff_getElem?.mp at_
  have mapped := congrArg (fun xs : List (Result Line) => xs[pc]?) same
  simp only [List.getElem?_map,Array.getElem?_toList,hit,Option.map_some] at mapped
  obtain ⟨original,seen,done⟩ := Option.map_eq_some'.mp mapped
  exact Match.retained ⟨pc,_,seen,atWidth done⟩

theorem float (ok : floatImplementations scope d = .ok ds) (member : out ∈ ds) : Retains d out := by
  refine ⟨header ok member,?_⟩
  obtain ⟨t,a,b,_,rfl,_,_,l,r⟩ := FloatFamilies.materializedBodies _ _ _ ok
  rcases (List.mem_cons.mp member) with rfl | member
  · exact rows l
  have eq : out = b := by simpa using member
  subst out
  exact rows r

end ViveProofs.Diagnostics.Signatures
