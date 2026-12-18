-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import ViveProofs.Packages.Codec.Write
import ViveProofs.Packages.Declarations.Union

namespace ViveProofs.Packages.Codec
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

open Vive.Compiler.Package (Member coalesce mergeMethods unionWith unionBy headerContract unionHeaders)

theorem map_then (a : Result α) (k : α → Result β) (f : β → γ) :
    (a >>= k).map f = (a >>= fun x => (k x).map f) := by cases a <;> rfl

theorem then_map (a : Result α) (f : α → β) (k : β → Result γ) :
    (a.map f >>= k) = (a >>= fun x => k (f x)) := by cases a <;> rfl

private theorem signature_name (m : Member) : (member m).signature.name = m.signature.name := rfl
private theorem worker_name (m : Member) : (member m).workerName = m.workerName := by
  unfold Member.workerName member; cases m.body <;> rfl
private theorem name (p : Proc) : (procedure p).name = p.name := rfl

theorem merge (a b : Member) : (member a).merge (member b) = (a.merge b).map member := by
  unfold Member.merge
  simp only [map_then]
  cases l : a.body <;> cases r : b.body <;>
    simp only [Option.map,member,l,r,procedure_stable,body_stable,name,map_then,Option.orElse] <;> repeat' first | rfl | split

def workerObligations (m : Member) := m.requirements.map fun u => (u.goal, u.selectedBodies)

/-- A successful merge keeps the first worker’s diagnostics. Its
    obligations have the same goals, typed dispatch paths and multiplicity
    as the second worker’s. -/
theorem merge_requirements {a b c : Member} (h : a.merge b = .ok c) :
    c.requirements = a.requirements ∧ (workerObligations a).Perm (workerObligations b) := by
  unfold Member.merge at h
  dsimp only at h
  constructor
  · repeat' first | cases h; rfl | contradiction | split at h
  split at h
  next good =>
    have same := (Bool.and_eq_true_iff.mp good).2
    change (a.requirements == b.requirements || (workerObligations a).isPerm (workerObligations b)) = true at same
    rcases Bool.or_eq_true_iff.mp same with eq|perm
    · simp [workerObligations,eq_of_beq eq]
    · have sameBEq : (instBEqProd : BEq (Requirements.Predicate × List ProcInstance)) =
          instBEqOfDecidableEq := by
        apply congrArg BEq.mk
        funext l r
        exact Bool.beq_eq_decide_eq l r
      rw [sameBEq] at perm
      exact List.isPerm_iff.mp perm
  next => contradiction

private theorem members (xs : List Member) :
    unionWith (xs.map member) Member.key Member.merge =
      (unionWith xs Member.key Member.merge).map (List.map member) :=
  Declarations.transport (by intro x; simp only [Member.key,signature_name,worker_name]) merge xs

open Vive.Compiler.Package (redirectConflict) in
private theorem redirect (us : List Image) (n : String) :
    redirectConflict (us.map image) n = redirectConflict us n := by
  let find := fun u : Image => u.members.find? (·.signature.name == n)
  have hit : (us.map image).findSome? find = (us.findSome? find).map member := by
    simp only [find,List.findSome?_map,List.map_findSome?,Function.comp_def,image,List.find?_map,signature_name]
  funext first
  unfold redirectConflict
  rw [List.length_map,hit]
  simp only [List.findSome?_map,Function.comp_def,image]
  cases us.findSome? find <;> rfl

theorem table (us : List Image) : mergeMethods (us.map image) = mergeMethods us := by
  unfold mergeMethods; simp only [List.forIn_map,redirect]; rfl

private theorem contract_stable (x : Vive.Source.Module) : header (headerContract (header x)) = header (headerContract x) := by
  have commute : headerContract (header x) = header (headerContract x) := by
    simp only [headerContract,header,Array.filterMap_map,Array.map_filterMap]
    congr 2
    funext d
    simp only [Function.comp_apply,show (declaration d).words = d.words from rfl]
    dsimp [declaration,line]
    split <;> try rfl
    split <;> rfl
  rw [commute,header_stable]

theorem coalesce_image (us : List Image) : coalesce (us.map image) = (coalesce us).map image := by
  have hs (xs : List Vive.Source.Module) : unionHeaders (xs.map header) = (unionHeaders xs).map (List.map header) := by
    exact Declarations.transport_rows (f := header) (key := fun h => h.file.getD "")
      (value := header ∘ headerContract) (fun _ => rfl) contract_stable xs
  have ss (xs : List SliceInterface) := Declarations.transport_rows (f := slice) (key := fun s => s.source.name)
      (value := slice) (fun _ => rfl) slice_stable xs
  simp only [coalesce,table,List.flatMap_map,image,←List.map_flatMap,members,hs,ss,map_then,then_map,
    List.map_map,List.filterMap_map,List.length_map]
  have empty (xs : List Vive.Source.Module) : (xs.map header).isEmpty = xs.isEmpty := by cases xs <;> rfl
  simp only [Function.comp_def,image,List.filterMap_map,empty]
  rfl

private theorem joinedHeaders (h : coalesce us = .ok d) :
    unionHeaders (us.flatMap (·.headers)) = .ok d.headers := by
  rw [coalesce] at h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨_,read,h⟩ := Result.bind_ok h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  cases h
  exact read

/-- Adding checked members without new headers preserves declaration parsing.
    Resuming with those members gives the complete admission result, including errors. -/
theorem admitSupplement (old : coalesce deps = .ok base)
    (ready : Vive.Frontend.packageDeclarations modules base.headers = .ok (source,headers))
    (fresh : coalesce (deps ++ [more]) = .ok combined) (empty : more.headers = []) :
    Vive.Compiler.Package.admit identity modules (deps ++ [more]) memo origins hidden data =
      Vive.Compiler.Package.admitDeclared identity memo origins hidden data combined source headers := by
  have hs := joinedHeaders fresh
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,empty,joinedHeaders old] at hs
  have same := Except.ok.inj hs
  simp only [Vive.Compiler.Package.admit,Vive.Compiler.Package.withDeclarations,fresh,Bind.bind,Except.bind,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ← same,ready]

end ViveProofs.Packages.Codec
