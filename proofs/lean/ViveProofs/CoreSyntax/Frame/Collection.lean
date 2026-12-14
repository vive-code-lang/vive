-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Body
import ViveProofs.CoreSyntax.Layouts.Inference.Index

/-! The schema collection follows the order of declarations in the
    original modules. Only frame headers contribute and their names
    must be distinct across the whole linked program. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame)
open Vive.Source (Module)
open Vive.Frontend.Layouts (schema frames Registry)
open Layouts.Index (Entry entries)
open Header (bind_iff)

inductive Ordered : List Entry → List Frame → Prop where
  | done : Ordered [] []
  | skip (ordinary : ¬IsFrame d) (rest : Ordered es fs) : Ordered ((path,d)::es) fs
  | frame (spec : Declared path d f) (rest : Ordered es fs) : Ordered ((path,d)::es) (f::fs)

def Unique (fs : List Frame) := (fs.map Frame.key).Nodup

private def clear (prior fs : List Frame) := ∀ f ∈ fs, Fresh f.key prior

private theorem distinct (prior fs : List Frame) (f : Frame) :
    Fresh f.key prior ∧ Unique fs ∧ clear (f::prior) fs ↔ Unique (f::fs) ∧ clear prior (f::fs) := by
  simp only [clear,List.forall_mem_cons]
  simp only [Unique,Fresh,List.map_cons,List.nodup_cons,List.mem_cons,not_or]
  constructor
  · rintro ⟨fresh,unique,all⟩
    refine ⟨⟨?_,unique⟩,fresh,fun x h => (all _ h).2⟩
    intro yes
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp yes
    exact (all _ mem).1 eq
  · rintro ⟨⟨head,unique⟩,fresh,all⟩
    exact ⟨fresh,unique,fun x h => ⟨fun e => head (List.mem_map.mpr ⟨x,h,e⟩),all x h⟩⟩

private def insert (fs : Registry) (e : Entry) := schema e.1 fs e.2

private theorem fold (es : List Entry) (prev : Registry) :
    es.foldlM insert prev = .ok out ↔
      ∃ fs, Ordered es fs ∧ Unique fs ∧ clear prev.rev fs ∧ out = fs.foldl Registry.push prev := by
  induction es generalizing prev with
  | nil =>
    constructor
    · intro yes; cases yes; exact ⟨[],.done,by simp [Unique],by simp [clear],rfl⟩
    · rintro ⟨_,empty,_,_,rfl⟩; cases empty; rfl
  | cons hd es ih =>
    obtain ⟨path,d⟩ := hd
    rw [List.foldlM_cons,bind_iff]
    simp only [ih,insert,schema_iff,Item]
    constructor
    · rintro ⟨g,step,fs,ordered,unique,off,result⟩
      rcases step with ⟨absent,rfl⟩ | ⟨f,decl,fresh,rfl⟩
      · exact ⟨_,.skip absent ordered,unique,off,result⟩
      · obtain ⟨all,old⟩ := (distinct ..).mp ⟨fresh,unique,off⟩
        exact ⟨_,.frame decl ordered,all,old,by simpa using result⟩
    · rintro ⟨fs,ordered,unique,off,result⟩
      cases ordered with
      | skip no tail => exact ⟨prev,.inl ⟨no,rfl⟩,fs,tail,unique,off,result⟩
      | frame decl tail =>
        obtain ⟨fresh,distinct_,newOff⟩ := (distinct ..).mpr ⟨unique,off⟩
        exact ⟨_,.inr ⟨_,decl,fresh,rfl⟩,_,tail,distinct_,newOff,by simpa using result⟩

private theorem flatten (ms : List Module) (fs : Registry) :
    ms.foldlM (fun seen m => m.declarations.foldlM (schema (m.file.getD "")) seen) fs =
      (entries ms).foldlM insert fs := by
  induction ms generalizing fs with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldlM_cons]
    simp only [ih,entries,List.flatMap_cons,List.foldlM_append,List.foldlM_map,insert,Array.foldlM_toList]

private theorem accumulated (fs : List Frame) (b : Registry) :
    (fs.foldl Registry.push b).rev = fs.reverse ++ b.rev := by
  induction fs generalizing b with
  | nil => rfl
  | cons f fs ih => simp [ih,Registry.push]

def Collection (ms : List Module) (fs : List Frame) := Ordered (entries ms) fs ∧ Unique fs

theorem frames_iff : frames ms = .ok fs ↔ Collection ms fs := by
  unfold frames
  rw [flatten,bind_iff]
  simp only [fold,pure,Except.pure,Except.ok.injEq,List.append_nil]
  constructor
  · rintro ⟨_,⟨xs,ordered,distinct_,_,rfl⟩,same⟩
    have e : xs = fs := by simpa [accumulated] using same
    exact e ▸ ⟨ordered,distinct_⟩
  · rintro ⟨ordered,distinct_⟩
    exact ⟨_,⟨fs,ordered,distinct_,by simp [clear,Fresh],rfl⟩,by simp [accumulated]⟩

end ViveProofs.CoreSyntax.Schemas

