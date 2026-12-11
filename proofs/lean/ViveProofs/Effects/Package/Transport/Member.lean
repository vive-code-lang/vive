-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive.Header
import ViveProofs.Effects.Package.Names
import ViveProofs.Json.Decode

/-! The logical header carries the member's effect names. On
    import the names receive fresh tokens in the same order. -/
namespace ViveProofs.Effects.Package.Transport
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open Lean (toJson)
open ViveProofs.Json (field?)

def effects (f : Member) := f.effects.map (·.text)

structure Advertised (f : Member) (j : Lean.Json) : Prop where
  object : Json.Object j
  name : field? j "name" = some (.str f.name.text)
  public : field? j "public" = some (.bool f.public)
  effects : field? j "effects" = some (toJson (effects f))

theorem member (f : Member) : Advertised f f.api := by
  unfold Member.api
  refine ⟨Json.object _,?_,?_,?_⟩
  all_goals rw [Json.get,List.reverse_append,List.lookup_append]; rfl

def tagged (m : Interface) (f : Member) :=
  f.api.mergeObj (Lean.Json.mkObj [("symbol",toJson (memberName m.package m.name f.name.text))])

theorem tagged_member (m : Interface) (f : Member) : Advertised f (tagged m f) ∧
    field? (tagged m f) "symbol" = some (.str (memberName m.package m.name f.name.text)) := by
  have h := member f
  rw [tagged,Json.merge_field h.object]
  refine ⟨⟨h.object.set _ _,?_,?_,?_⟩,?_⟩
  all_goals simp only [Json.get_set h.object,h.name,h.public,h.effects]; rfl

structure Decoded (j : Lean.Json) (f : Member) : Prop where
  name : j.getObjValAs? String "name" = .ok f.name.text
  public : j.getObjValAs? Bool "public" = .ok f.public
  effects : j.getObjValAs? (Array String) "effects" = .ok (effects f)

private theorem names (xs : Array String) : (xs.map textToken).map (·.text) = xs := by
  simp [Array.map_map,Function.comp_def,textToken,Vive.Surface.Site.token]

theorem imported (ok : memberFrom doc = .ok f) : Decoded doc f := by
  unfold memberFrom at ok
  obtain ⟨label,first,ok⟩ := bind_ok ok
  repeat' first
    | (cases Except.ok.inj ok; refine ⟨first,by assumption,?_⟩; simp only [effects,names]; assumption)
    | obtain ⟨_,_,ok⟩ := bind_ok ok
    | split at ok

structure Agreement (a b : Member) : Prop where
  name : b.name.text = a.name.text
  public : b.public = a.public
  effects : effects b = effects a

theorem Advertised.imported (printed : Advertised a j) (read : Decoded j b) : Agreement a b := by
  have name := read.name
  have pub := read.public
  have eff := read.effects
  rw [Json.decoded printed.name] at name
  rw [Json.decoded printed.public] at pub
  rw [Json.decoded printed.effects,Json.strings] at eff
  exact ⟨(Except.ok.inj name).symm,(Except.ok.inj pub).symm,(Except.ok.inj eff).symm⟩

theorem member_roundtrip (ok : memberFrom f.api = .ok g) : Agreement f g := (member f).imported (imported ok)

end ViveProofs.Effects.Package.Transport
