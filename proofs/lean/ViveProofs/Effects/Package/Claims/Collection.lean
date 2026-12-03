-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Table
import ViveProofs.Effects.Package.Prototypes.Selection

/-! The actual per-file claim map contains exactly the implementing
    declarations of locally resolved shared members. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open LocalUnits (defines record)
open Vive.Core.Result (bind_ok)

def marked (m : Interface) (d : Decl) := m.members.contains d.name.text && defines d

def one (m : Interface) (file : InputFile) (d : Decl) : List Claim :=
  if marked m d then [⟨m,file,d⟩] else []

def collect (s : Scope) (file : InputFile) :=
  match file.parsed,s.module? file.module with
  | some u,.ok m => u.declarations.toList.flatMap (one m file)
  | _,_ => []

def claims (i : Inputs) := i.units.toList.flatMap (collect i.scope)

theorem recording {file : InputFile} (ok : record m file.disk defs d = .ok out) :
    Writes defs.claims (one m file d) out.claims := by
  unfold record at ok
  cases cand : Prototype.candidate? m d <;> simp only [cand,pure_bind] at ok
  case some f =>
    obtain ⟨_,_,ok⟩ := bind_ok ok
    cases ok
    simp [one,marked,Prototypes.declaration_only (Prototypes.candidate_iff.mp cand)]
    exact .refl
  cases hit : m.members[d.name.text]? <;> rw [hit] at ok
  · cases ok
    simp [one,marked,Std.HashMap.contains_eq_isSome_getElem?,hit]
    exact .refl
  by_cases use_ : defines d <;> simp only [use_,Bool.false_eq_true,↓reduceIte,pure_bind] at ok
  · obtain ⟨_,taken,ok⟩ := bind_ok ok
    cases ok
    simp [one,marked,Std.HashMap.contains_eq_isSome_getElem?,hit,use_]
    exact claimed taken
  · cases ok; simp [one,marked,use_]; exact .refl

theorem appended (ok : LocalUnits.append i env deps acc file = .ok out) :
    Writes acc.claims (collect i.scope file) out.claims := by
  unfold LocalUnits.append at ok
  cases opt : file.parsed <;> rw [opt] at ok
  · cases ok; simp [collect,opt]; exact .refl
  obtain ⟨m,mod,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨defs,mark_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases ok
  simp only [collect,opt,mod]
  exact writes_fold LocalUnits.Definitions.claims (one m file) (fun _ _ _ hit => recording hit) mark_

theorem loaded (ok : LocalUnits.load i env deps required = .ok out) : Writes {} (claims i) out.claims :=
  writes_fold LocalUnits.claims (collect i.scope) (fun _ _ _ hit => appended hit) ok

def Implements (i : Inputs) (c : Claim) :=
  c.file ∈ i.units ∧ i.scope.module? c.file.module = .ok c.owner ∧ ∃ u, c.file.parsed = some u ∧ c.decl ∈ u.declarations ∧
    c.decl.name.text ∈ c.owner.members ∧ defines c.decl

theorem claim_iff : c ∈ claims i ↔ Implements i c := by
  constructor
  · intro seen
    obtain ⟨file,mem,hit⟩ := List.mem_flatMap.mp seen
    unfold collect at hit
    split at hit <;> try contradiction
    rename_i u m parsed mod
    obtain ⟨d,decl,yes⟩ := List.mem_flatMap.mp hit
    unfold one at yes
    split at yes <;> try contradiction
    rename_i good
    cases List.mem_singleton.mp yes
    exact ⟨Array.mem_toList.mp mem,mod,u,parsed,Array.mem_toList.mp decl,
      Std.HashMap.mem_iff_contains.mpr (Bool.and_eq_true_iff.mp good).1,(Bool.and_eq_true_iff.mp good).2⟩
  · rintro ⟨file,lookup,u,parsed,d_,member,def_⟩
    refine List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr file,?_⟩
    simp only [collect,parsed,lookup]
    refine List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr d_,?_⟩
    simp [one,marked,Std.HashMap.mem_iff_contains.mp member,def_]

theorem unique (ok : LocalUnits.load i env deps required = .ok out)
    (left : Implements i a) (right : Implements i b) (same : a.key = b.key) : a = b :=
  (loaded ok).unique (claim_iff.mpr left) (claim_iff.mpr right) same

end ViveProofs.Effects.Package.Claims
