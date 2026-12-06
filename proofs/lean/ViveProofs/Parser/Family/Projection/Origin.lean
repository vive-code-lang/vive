-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Projection.Expansion
import ViveProofs.CodeColumns.Scope.Members
import Vive.Surface.Frame.Family.Pass

/-! Nested projection preserves an original physical entry for each
    resulting code row. Its value comes from substituting the bound
    environment exactly once, before the optional lexical sort. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.Substitution (instantiate)
open Vive.Surface.Frame.Substitution renaming Bindings → Env
open Vive.Surface.Frame.CodeProjection (indent members)
open Vive.Surface.Frame.FamilyPass (original)
namespace Projection

def Binds (P : Env → Prop) (codes : Vive.Surface.Frame.Codes) (path : String) :=
  ∀ r env f, P env → Selected codes path r env f → ∀ vs ∈ f.rows.toList, P (env.insertMany (Vive.Surface.Frame.Substitution.columns f.names vs))

def Captured (before : List ExpandedRow) (P : Env → Prop) (x : ExpandedRow) :=
  ∃ row ∈ before, ∃ env, P env ∧ x ∈ (members (instantiate row.origin row.text (indent row) env "  ")).toList

theorem Captured.include_ (h : Captured xs P r) (all_ : ∀ x ∈ xs, x ∈ ys) : Captured ys P r := by
  obtain ⟨x,mem,proof⟩ := h; exact ⟨x,all_ _ mem,proof⟩

theorem origin (plan : Rows codes path lines env margin xs ys) (ok : Binds P codes path) (valid : P env) (hit : x ∈ ys) :
    Captured xs P x := by
  let one := fun env m xs ys (_ : Rows codes path lines env m xs ys) => P env → x ∈ ys → Captured xs P x
  let many := fun env names m xs vs ys (_ : Copies codes path lines env names m xs vs ys) =>
    (∀ v ∈ vs, P (env.insertMany (Vive.Surface.Frame.Substitution.columns names v))) → x ∈ ys → Captured xs P x
  refine Rows.rec (motive_1:=one) (motive_2:=many) ?_ ?_ ?_ ?_ ?_ plan valid hit
  · intros; simp [one]
  · intro r m env tail out aligned _ _ ih valid hit
    rcases List.mem_append.mp hit with h|h
    · exact ⟨_,.head _,_,valid,by simpa only [aligned] using h⟩
    · exact (ih valid h).include_ (fun _ m => .tail _ m)
  · intro r m ts stop env f tail first body next expanded out _ _ _ sel cut _ _ inner rest valid hit
    rcases List.mem_append.mp hit with h|h
    · exact (inner (ok _ _ _ valid sel) h).include_ (fun _ v => .tail _ (List.dropWhile_subset _ (cut.source.symm ▸ List.mem_append_left _ v)))
    · exact (rest valid h).include_ (fun _ v => .tail _ (List.dropWhile_subset _ (cut.source.symm ▸ List.mem_append_right _ v)))
  · intros; simp [many]
  · intro env names values m body rows tail out _ _ left right valid hit
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp valid
    rcases List.mem_append.mp hit with h|h
    · exact left one h
    · exact right more h

theorem spelling (hit : x ∈ (members row).toList) :
    x = row ∨ ∃ cells ⊆ Vive.Source.tokens row.text,
      x = {text := "  " ++ String.intercalate " " cells, origin := {number:=row.origin.number}} := by
  unfold members at hit
  split at hit
  · exact .inl (List.mem_singleton.mp hit)
  · obtain ⟨child,mem,rfl⟩ := List.mem_map.mp hit
    exact .inr ⟨_,(ViveProofs.CodeColumns.Members.origin mem).tokens,rfl⟩

def endRow (n : Nat) := original (n+1) "end"

def intro (file : String) (lines : Array String) (pos : Nat) (row : ExpandedRow) :=
  ∃ types data out, Intro file ((Vive.Source.tokens lines[pos]!).drop 1) (pos+1) types data out ∧ row ∈ out.toList

theorem row_origin (plan : Expansion path lines pos previous books index stop ys) (ok : Binds P index.codes path)
    (valid : P {}) (m : x ∈ ys) :
    intro path lines pos x ∨ (∃ n, n < lines.size ∧ x = endRow n) ∨
      (∃ j, ∃ hj : j < lines.size, x = original (j+1) lines[j]) ∨
      (∃ j, ∃ hj : j < lines.size, ∃ env margin, P env ∧
        x ∈ (members (instantiate {number:=j+1} lines[j] margin env "  ")).toList) := by
  obtain ⟨n,schema,rest,expanded,entries,head,_,live,_,slice,_,_,_,_,rows,order,title,rfl⟩ := plan
  rw [List.mem_append] at m
  rcases m with pre|data
  · exact .inl ⟨_,_,_,title,pre⟩
  simp only [Array.push_toList,Array.toList_append,List.mem_append,List.mem_singleton] at data
  rcases data with (hd|entry)|end_
  · have eq : x = schema := hd
    exact .inr (.inr (.inl (member (lines:=lines) (pos:=pos) (stop:=n) (by simp [slice,eq]))))
  · have here : x ∈ expanded := by
      split at order
      · exact order.1.mem_iff.mp entry
      · rwa [order] at entry
    obtain ⟨r,found,env,scope,eq⟩ := origin rows ok valid here
    have item : r ∈ rest := by split at found <;> first | exact found | exact List.mem_of_mem_drop found
    obtain ⟨i,hi,rfl⟩ := member (lines:=lines) (pos:=pos) (stop:=n) (by rw [slice]; exact .tail _ item)
    exact .inr (.inr (.inr ⟨i,hi,env,_,scope,eq⟩))
  · exact .inr (.inl ⟨n,live,end_⟩)

theorem intro_site (h : intro path lines pos row) : row.origin = {number:=pos+1} := by
  obtain ⟨types,data,rs,title,mem⟩ := h
  unfold Intro at title
  split at title
  · obtain ⟨_,_,rfl⟩ := title
    rw [Array.toList_map] at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · rw [title] at mem
    cases List.mem_singleton.mp mem
    rfl

end Projection

end ViveProofs.Parser.Family
