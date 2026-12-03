-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Nominal.Bindings
import ViveProofs.Inference.Package.Implementation.Transfer.Loans

/-! Publishing inferred loan parents preserves the full ordered
    list of root type names, hence its reachable declarations. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Std (HashMap)
open Effects.Package.Emission (view advertised revision lookup)
open Implementation.Transfer (loan_size origin_position)
open Publication (loanOrigins)

private theorem params (f : Member) (ls : Array ResidentInput) :
    (loanOrigins f ls).params.map ParamDecl.type = f.params.map ParamDecl.type := by
  apply Array.ext (by simp [loan_size])
  intro i a b
  rw [Array.getElem_map,Array.getElem_map]
  have l : i < (loanOrigins f ls).params.size := by simpa using a
  have r : i < f.params.size := by simpa using b
  have eq := origin_position f ls i
  simp only [Array.getElem?_eq_getElem l,Array.getElem?_eq_getElem r,Option.map_some,Option.some.injEq] at eq
  rw [Option.some.inj eq]; rfl

private theorem loan (f : Member) (ls : Array ResidentInput) : (loanOrigins f ls).typeNames = f.typeNames := by
  have read (ps : Array ParamDecl) :
      ps.toList.flatMap (fun p => p.type.toList.flatMap typeChildren) =
        (ps.map ParamDecl.type).toList.flatMap (fun t => t.toList.flatMap typeChildren) := by
    simp [List.flatMap_map]
  unfold Member.typeNames
  rw [read (loanOrigins f ls).params,read f.params,params]
  rfl

private theorem names (env m k f) : (advertised env m k f).typeNames = f.typeNames := by
  unfold advertised revision
  split
  · cases env.residentInputs[memberName m.package m.name k]? <;> simp [loan]
  · rfl

private def publicNames (f : Member) := if f.public then some f.typeNames else none

private theorem pub (env m k f) : publicNames (advertised env m k f) = publicNames f := by
  have eq := congrArg Member.public (Effects.Package.Emission.advertised_eq env m k f)
  unfold publicNames
  rw [eq,names]

private theorem exposed (s env m) (k : String) :
    ((view s env m).members[k]?).bind publicNames = (m.members[k]?).bind publicNames := by
  rw [lookup]
  split
  · cases m.members[k]? <;> simp [pub]
  · rfl

private theorem hidden (s env m) (k : String) : (view s env m).members[k]!.typeNames = m.members[k]!.typeNames := by
  simp only [HashMap.getElem!_eq_getD_default,HashMap.getD_eq_getD_getElem?,lookup]
  split
  · cases m.members[k]? <;> simp [names]
  · rfl

private theorem visible_names (m : Interface) :
    m.payload.functions.toList.map Member.typeNames = m.order.toList.filterMap (fun k => m.members[k]?.bind publicNames) := by
  have each (v : Option Member) : (v.bind fun f => if f.public then some f else none).map Member.typeNames =
      v.bind publicNames := by
    cases v with
    | none => rfl
    | some f => by_cases e : f.public <;> simp [publicNames,e]
  simp [Interface.payload,List.map_filterMap,each]

theorem roots_view (s env m) : roots (view s env m) = roots m := by
  have visible : (view s env m).payload.functions.toList.map Member.typeNames = m.payload.functions.toList.map Member.typeNames := by
    rw [visible_names,visible_names]
    simp [exposed]
  have final_ : (view s env m).payload.finalizers.toList.map Member.typeNames = m.payload.finalizers.toList.map Member.typeNames := by
    simp [Interface.payload,Function.comp_def,hidden]
  have public_ : (view s env m).payload.publicTypes = m.payload.publicTypes := rfl
  unfold roots
  simp [List.flatMap,public_,visible,final_]

theorem needs_view (s env m) : Needs (view s env m) = Needs m := by
  unfold Needs
  rw [roots_view]
  rfl

theorem used_view (s env m) : Used (view s env m) = Used m := by
  unfold Used
  rw [needs_view]

end ViveProofs.Inference.Package.Nominal
