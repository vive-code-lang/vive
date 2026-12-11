-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Transfer.Member
import ViveProofs.Effects.Package.Query

/-! The public compact query reconstructs the original
    header's names, nominal references, access modes, origins
    and result. The exported effect list and call templates
    use the declaring module and its visible names. -/

namespace ViveProofs.Inference.Package.Implementation.Transfer

open Vive.Surface Vive.Surface.Package

open ViveProofs.Json (field?)
open ViveProofs.Effects.Package

def display (m : Interface) (f : Member) : Driver.SignatureInfo :=
  callableInfo m (token f.name) f.params f.result #[] f.effects

theorem Received.display (h : Received s m f logical owner entry) : Signatures.ordinary owner entry = Transfer.display m f := by
  have effects : entry.effects.toList.map Token.text = f.effects.toList.map Token.text := by
    simp only [←Array.toList_map]
    exact congrArg Array.toList h.copied.header.effects
  unfold Signatures.ordinary Transfer.display callableInfo
  simp only [Id.run,pure,bind,Interface.origin,Interface.qualifiedName,h.module_,h.package,h.copied.name,h.copied.params,h.copied.result,
    spelling,effects,Array.toList_map,List.map_map,Function.comp_def,copy,decoded,token_text]
  simp [Driver.SignatureParameter.declared,Driver.SignatureParameter.declaredWith,token_text,spelling,Function.comp_def,textToken,Site.token]

theorem position_info {i : Nat} (src : f.params[i]? = some p) (ty : p.type = some t) :
    (display m (published env m n f)).parameters[i]? =
      some (Signatures.parameter (fill (inherited f.params (loans env (key m n)).toList i) p) t) := by
  apply Signatures.parameter_at
  · rw [published,origin_position,src]
    rfl
  · exact ty

theorem explicit_info {i : Nat} (src : f.params[i]? = some p) (ty : p.type = some t) (origin : p.origin = some a) :
    (display m (published env m n f)).parameters[i]? = some (Signatures.parameter p t) :=
  Signatures.parameter_at (authored_origin src origin) ty

theorem success_info : (display m (published env m n f)).success = [("result",f.result.spelling)] := rfl

theorem display_name : (display m (published env m n f)).name = Signatures.qualified m f.name.text := rfl

theorem Offered.exposed (h : Offered s env logical m n f expected physical) (pub : f.public)
    (snap : Signatures.Snapshot logical ms) :
    Signatures.Exposed m.package ms (display m (published env m n f)) := by
  obtain ⟨_,read,loaded⟩ := snap
  obtain ⟨owner,mem,from_⟩ := loaded.member (Transport.present read h.field)
  obtain ⟨entry,r⟩ := h.reloaded h.field from_.api
  have public_ : entry.public := r.copied.header.public.symm ▸ pub
  exact ⟨owner,mem,r.package,.member r.stored.1 ⟨public_,r.stored.2.2⟩ r.display⟩

def Shows (j : Lean.Json) (row : Driver.SignatureInfo) :=
  ∃ xs, field? j "signatures" = some (.arr xs) ∧ row.report ∈ xs

theorem Offered.query (h : Offered s env logical m n f expected physical) (pub : f.public)
    (pick_ : request = none ∨ request = some (Signatures.qualified m f.name.text))
    (ok : callableSignatures m.package logical request = .ok doc) : Shows doc (display m (published env m n f)) := by
  obtain ⟨ms,rows,snap,_,rfl,mem⟩ := Signatures.report_rows ok
  let row := display m (published env m n f)
  have hit : row ∈ rows := (mem _).mpr ⟨h.exposed pub snap,pick_⟩
  refine ⟨rows.toArray.map Driver.SignatureInfo.report,?_,Array.mem_map.mpr ⟨row,by simpa using hit,rfl⟩⟩
  rw [Signatures.encode,Json.get]
  rfl

theorem Offered.single (h : Offered s env logical m n f expected physical) (pub : f.public)
    (snap : Signatures.Snapshot logical ms) (names : (Signatures.names m.package ms).Nodup)
    (allowed : Signatures.Allowed m.package (some (Signatures.qualified m f.name.text)) ms) :
    callableSignatures m.package logical (some (Signatures.qualified m f.name.text)) =
      .ok (Signatures.encode [display m (published env m n f)]) := by
  rw [←display_name (env := env) (n := n)] at allowed ⊢
  exact Signatures.single_report snap names (h.exposed pub snap) allowed

end ViveProofs.Inference.Package.Implementation.Transfer
