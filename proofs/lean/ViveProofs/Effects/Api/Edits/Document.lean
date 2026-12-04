-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Rows

/-! The canonical payload uses the module's type and provider
    information and only the selected procedures and schemes.
    A named request takes its type roots from these signatures. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open ViveProofs.Surface.Rewrite (Paired)

structure Context (i j : Interface) (bulk : Bool) : Prop where
  shapes : Shapes i.checked.types j.checked.types
  module_ : i.moduleName = j.moduleName
  provider : i.provider = j.provider
  profile : i.internalBytes = j.internalBytes
  roots : bulk → i.publicTypes = j.publicTypes

def Scheme (x y : String × NumericScheme) := x.1 = y.1 ∧ x.2.decl = y.2.decl

abbrev Schemes := Paired Scheme

private theorem mapped {r : α → β → Prop} {xs : Array α} {ys : Array β} {f : α → γ} {g : β → γ}
    (h : Paired r xs ys) (each : ∀ x y, r x y → f x = g y) : xs.map f = ys.map g := by
  apply Array.ext (by simp [h.1])
  intro i a b
  simp only [Array.getElem_map]
  exact each _ _ (h.2 i _ _)

private theorem flat {r : α → β → Prop} {xs : Array α} {ys : Array β} {f : α → Array γ} {g : β → Array γ}
    (h : Paired r xs ys) (each : ∀ x y, r x y → f x = g y) : xs.flatMap f = ys.flatMap g := by
  rw [Array.flatMap_def,Array.flatMap_def,mapped h each]

theorem Procedures.args (h : Procedures i j xs ys) (get : Array (String × Ty) → Ty → Array α) :
    (xs.map Prod.snd).flatMap (fun f => get f.params f.result) = (ys.map Prod.snd).flatMap (fun f => get f.params f.result) := by
  rw [Array.flatMap_map,Array.flatMap_map]
  apply flat h
  intro x y hdr
  dsimp only [Function.comp_def]
  rw [hdr.2.params,hdr.2.result]

theorem Procedures.profile (h : Procedures i j xs ys) (eq : i.internalBytes = j.internalBytes) :
    Driver.profile (xs.map Prod.snd) i.internalBytes = Driver.profile (ys.map Prod.snd) j.internalBytes := by
  unfold Driver.profile
  rw [eq,h.args (fun ps _ => ps.map Prod.snd)]

theorem Procedures.providers (h : Procedures i j xs ys) (eq : i.provider = j.provider) :
    Driver.hostSchemas i (xs.map Prod.snd) = Driver.hostSchemas j (ys.map Prod.snd) := by
  unfold Driver.hostSchemas
  rw [eq]
  apply congrArg (Driver.hostSchemasFor _)
  exact h.args (fun ps _ => ps.filterMap fun (_,ty) => match ty with | .host n => some n | _ => none)

theorem Schemes.roots (h : Schemes xs ys) (types : Shapes a b) :
    xs.flatMap (Driver.schemeRoots a ·.2) = ys.flatMap (Driver.schemeRoots b ·.2) := by
  rw [types.schemes]
  apply flat h
  intro x y eq
  unfold Driver.schemeRoots
  rw [eq.2]

private def row (x : String × NumericScheme) := (x.1,SyntaxJson.numericScheme x.2.decl)

theorem Schemes.syntax (h : Schemes xs ys) : xs.toList.map row = ys.toList.map row := by
  rw [←Array.toList_map,←Array.toList_map]
  congr 1
  exact mapped h (fun x y eq => by unfold row; rw [eq.1,eq.2])

theorem Context.extra (h : Context i j bulk) (ts : Array Ty) :
    (if bulk then ts ++ i.publicTypes.toArray.map Ty.named else ts) = (if bulk then ts ++ j.publicTypes.toArray.map Ty.named else ts) := by
  split <;> first | rw [h.roots (by assumption)] | rfl

theorem document (env : Context i j bulk) (all_ : Procedures i j xs ys) (ts : Schemes us vs) :
    i.describeApi xs us bulk = j.describeApi ys vs bulk := by
  have s := env.shapes
  have labels := ts.syntax
  unfold row at labels
  have empty : us.isEmpty = vs.isEmpty := by simp [Array.isEmpty,ts.1]
  unfold Interface.describeApi
  dsimp only
  rw [all_.definitions s,all_.profile env.profile,env.module_,all_.providers env.provider,
    all_.args (fun ps result => (ps.map Prod.snd).push result),ts.roots s,env.extra,s.select,
    empty,labels,s.domains,s.records,s.positions,s.variants,s.resources]

end ViveProofs.Effects.Api.Edits
