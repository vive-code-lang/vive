-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import ViveProofs.Packages.Codec.Write
import ViveProofs.Packages.Declarations.Union

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

open Vive.Compiler.Package (Member coalesce mergeMethods unionBy headerContract unionHeaders)
open Declarations.Directory

theorem map_then (a : Result α) (k : α → Result β) (f : β → γ) :
    (a >>= k).map f = (a >>= fun x => (k x).map f) := by cases a <;> rfl

theorem then_map (a : Result α) (f : α → β) (k : β → Result γ) :
    (a.map f >>= k) = (a >>= fun x => k (f x)) := by cases a <;> rfl

private theorem signature_name (m : Member) : (member m).signature.name = m.signature.name := rfl
private theorem worker_name (m : Member) : (member m).workerName = m.workerName := by
  unfold Member.workerName member; cases m.body <;> rfl
private theorem proc_wire (p : Proc) : toJson (procedure p) = toJson p := write_procedure p
private theorem body_wire (b : Vive.Compiler.Package.Body) : toJson (body b) = toJson b := write_body b
private theorem name (p : Proc) : (procedure p).name = p.name := rfl

theorem merge (a b : Member) : (member a).merge (member b) = (a.merge b).map member := by
  unfold Member.merge
  simp only [map_then]
  cases l : a.body <;> cases r : b.body <;>
    simp only [Option.map,member,l,r,proc_wire,body_wire,name,map_then,Option.orElse] <;> repeat' first | rfl | split

private abbrev State := MProd (Std.HashMap String Member) (Array String)
private def Match (s t : State) := Related member s.fst t.fst ∧ t.snd = s.snd
private def next (m : Member) (s : State) : Result (ForInStep State) := do
  let n := m.signature.name
  unless m.workerName == n do
    throw s!"package member '{n}' contains a checked body named '{m.workerName}'"
  if let some old := s.fst[n]? then
    return .yield ⟨s.fst.insert n (← old.merge m),s.snd⟩
  return .yield ⟨s.fst.insert n m,s.snd.push n⟩

private theorem step (a : Member) (s t : State) (h : Match s t) : Moves Match (next a s) (next (member a) t) := by
  unfold next
  simp only [signature_name,worker_name]
  split
  · simp only [pure_bind]
    rw [h.1 a.signature.name]
    cases s.fst[a.signature.name]? with
    | none =>
      right
      exact ⟨_,_,rfl,rfl,h.1.insert _ _,congrArg (fun xs : Array String => xs.push a.signature.name) h.2⟩
    | some b =>
      rw [show Option.map member (some b) = some (member b) from rfl]
      simp only [merge]
      cases b.merge a with
      | error e => exact .inl ⟨_,rfl,rfl⟩
      | ok c => exact .inr ⟨_,_,rfl,rfl,h.1.insert _ _,h.2⟩
  · exact .inl ⟨_,rfl,rfl⟩

private def collect (s : State) : Result (List Member) := .ok (s.snd.toList.map (s.fst[·]!))
private def batch (xs : List Member) := forIn xs (⟨{},#[]⟩ : State) next >>= collect

private theorem collect_eq (s t : State) (h : Match s t) : collect t = (collect s).map (List.map member) := by
  have at_ (n : String) : t.fst[n]! = member s.fst[n]! := by
    rw [Std.HashMap.getElem!_eq_get!_getElem?,Std.HashMap.getElem!_eq_get!_getElem?,h.1]
    cases s.fst[n]? <;> rfl
  simp [collect,Except.map,List.map_map,Function.comp_def,h.2,at_]

private theorem batch_eq (xs : List Member) : batch (xs.map member) = (batch xs).map (List.map member) :=
  scan next step collect (List.map member) collect_eq xs ⟨.empty,rfl⟩

private theorem coalesce_eq (us : List Image) : coalesce us = (do
    let ms ← batch (us.flatMap (·.members))
    return {
      headers := ← unionHeaders (us.flatMap (·.headers))
      records := ← unionBy (us.flatMap (·.records)) (·.name)
      slices := ← unionBy (us.flatMap (·.slices)) (·.source.name)
      residents := ← unionBy (us.flatMap (·.residents)) Prod.fst
      methods := ← mergeMethods us
      members := ms }) := by
  simp only [coalesce,batch,bind_assoc]
  rfl

theorem table (us : List Image) : mergeMethods (us.map image) = mergeMethods us := by
  unfold mergeMethods; simp only [List.forIn_map]; rfl

private theorem contract_wire (x : Vive.Source.Module) : toJson (headerContract (header x)) = toJson (headerContract x) := by
  have commute : headerContract (header x) = header (headerContract x) := by
    simp only [headerContract,header,Array.filter_map,Array.map_map]
    rfl
  rw [commute]
  exact write_header _

theorem coalesce_image (us : List Image) : coalesce (us.map image) = (coalesce us).map image := by
  have hs (xs : List Vive.Source.Module) : unionHeaders (xs.map header) = (unionHeaders xs).map (List.map header) := by
    letI : Lean.ToJson Vive.Source.Module := ⟨fun h => toJson (headerContract h)⟩
    exact Declarations.transport_rows (f := header) (key := fun h => h.file.getD "") (fun _ => rfl) contract_wire xs
  have ss (xs : List SliceInterface) := Declarations.transport_rows (f := slice) (key := fun s => s.source.name) (fun _ => rfl) write_slice xs
  simp only [coalesce_eq,table,List.flatMap_map,image,←List.map_flatMap,batch_eq,hs,ss,map_then,then_map]
  rfl

private theorem joinedHeaders (h : coalesce us = .ok d) :
    unionHeaders (us.flatMap (·.headers)) = .ok d.headers := by
  rw [coalesce_eq] at h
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
    Vive.Compiler.Package.admit identity modules (deps ++ [more]) memo origins hidden refine_ edits data =
      Vive.Compiler.Package.admitDeclared identity memo origins hidden refine_ edits data combined source headers := by
  have hs := joinedHeaders fresh
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,empty,joinedHeaders old] at hs
  have same := Except.ok.inj hs
  simp only [Vive.Compiler.Package.admit,Vive.Compiler.Package.withDeclarations,fresh,Bind.bind,Except.bind,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ← same,ready]

end ViveProofs.Packages.Codec
