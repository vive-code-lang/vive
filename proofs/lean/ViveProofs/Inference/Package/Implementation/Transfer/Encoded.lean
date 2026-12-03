-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Transfer.Origins
import ViveProofs.Effects.Package.Transport

/-! The member JSON and the symbol-tagged entry contain the
    same ordered contracts and loan labels. Reading either
    reconstructs their exact parameter and result syntax
    with fresh archive tokens. -/

namespace ViveProofs.Inference.Package.Implementation.Transfer

open Vive.Surface Vive.Surface.Package

open Lean (toJson)
open Vive.Core.Result (bind_ok)
open ViveProofs.Json (field?)
open ViveProofs.Effects.Package
open ViveProofs.Surface.Rewrite (mapM_ok)

structure Printed (f : Member) (j : Lean.Json) : Prop where
  params : field? j "params" = some (toJson (f.params.map paramToJson))
  result : field? j "result" = some (typeToJson f.result)
  origins : field? j "origins" = Transfer.origins f.params

theorem printed (f : Member) : Printed f f.api := by
  unfold Member.api
  constructor
  · rw [Json.get,List.reverse_append,List.lookup_append]; rfl
  · rw [Json.get,List.reverse_append,List.lookup_append]; rfl
  · rw [Json.get,List.reverse_append,List.lookup_append]
    unfold origins
    by_cases h : (originFields f.params).isEmpty <;> simp only [h,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem tagged (m : Interface) (f : Member) : Printed f (Transport.tagged m f) := by
  have obj := (Transport.member f).object
  rw [Transport.tagged,Json.merge_field obj]
  obtain ⟨a,b,c⟩ := printed f
  constructor <;> rw [Json.get_set obj] <;> assumption

structure Loaded (j : Lean.Json) (f : Member) : Prop where
  source : f.name = textToken f.name.text
  params : ∃ ps, j.getObjValAs? (Array Lean.Json) "params" = .ok ps ∧ ps.mapM (memberParam j) = .ok f.params
  result : ∃ ty, j.getObjVal? "result" = .ok ty ∧ typeFromJson ty = .ok f.result

theorem loaded (ok : memberFrom j = .ok f) : Loaded j f := by
  unfold memberFrom at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨ps,arr,ok⟩ := bind_ok ok
  obtain ⟨_,read,ok⟩ := bind_ok ok
  repeat' first
    | (cases Except.ok.inj ok
       refine ⟨rfl,⟨ps,arr,read⟩,?_,?_,?_⟩)
    | obtain ⟨_,_,ok⟩ := bind_ok ok
    | split at ok
  all_goals assumption

structure Copied (f g : Member) : Prop where
  name : g.name = token f.name
  params : g.params = f.params.map copy
  result : g.result = restored f.result
  header : Transport.Agreement f g

theorem copied (src : Printed f j) (public_ : Transport.Advertised f j)
    (unique : distinct f.params) (ok : memberFrom j = .ok g) : Copied f g := by
  obtain ⟨name,⟨ps,arr,parse⟩,ty,field_,result⟩ := loaded ok
  rw [Json.decoded src.params,Json.documents] at arr
  cases Except.ok.inj arr
  cases Option.some.inj (src.result.symm.trans (congrArg Except.toOption field_))
  have keeps := public_.imported (Transport.imported ok)
  rw [keeps.name] at name
  refine ⟨name,?_,Except.ok.inj (result.symm.trans (type_transfer _)),keeps⟩
  obtain ⟨size,each⟩ := (mapM_ok _ _ _).mp parse
  apply Array.ext (by simpa using size.symm)
  intro i l r
  have position : i < f.params.size := by simpa using r
  have item := each i (by simp [position]) l
  rw [Array.getElem_map] at item ⊢
  exact Except.ok.inj (item.symm.trans (read_parameter (origin_at src.origins unique (Array.getElem_mem position))))

theorem member_transfer (unique : distinct f.params) (ok : memberFrom f.api = .ok g) : Copied f g :=
  copied (printed f) (Transport.member f) unique ok

theorem tagged_transfer (unique : distinct f.params) (ok : memberFrom (Transport.tagged m f) = .ok g) : Copied f g :=
  copied (tagged m f) (Transport.tagged_member ..).1 unique ok

end ViveProofs.Inference.Package.Implementation.Transfer
