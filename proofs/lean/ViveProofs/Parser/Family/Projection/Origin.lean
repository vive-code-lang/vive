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

def Preserves (P : Env → Prop) (env : Env) : Vive.Surface.Frame.FamilyDirective.Action → Prop
  | .binding key value => P (env.insert key value)
  | .rows f _ => ∀ vs ∈ f.rows.toList, P (env.insertMany (Vive.Surface.Frame.Substitution.columns f.names vs))

def Binds (P : Env → Prop) (codes : Vive.Surface.Frame.Codes) (path : String) :=
  ∀ lines r env prev stop d, P env → Choice codes path lines r env prev (some (stop,d)) → Preserves P env d

/-- The caller's margin is also removed from its indented body. Only
    ordinary members at the margin may split into grouped entries. -/
def emittedRows (grouped : Bool) (row : ExpandedRow) (margin : Nat) (env : Env) :=
  let bound := boundRow margin env row
  members (grouped && indent row == margin && !Vive.Surface.Frame.FamilyFragment.invokes bound) bound

def Captured (grouped : Bool) (before : List ExpandedRow) (P : Env → Prop) (x : ExpandedRow) :=
  ∃ row ∈ before, ∃ env margin, P env ∧ margin ≤ indent row ∧ x ∈ (emittedRows grouped row margin env).toList

theorem Captured.include_ (h : Captured grouped xs P r) (all_ : ∀ x ∈ xs, x ∈ ys) : Captured grouped ys P r := by
  obtain ⟨x,mem,proof⟩ := h; exact ⟨x,all_ _ mem,proof⟩

theorem origin (plan : Rows grouped codes path lines env prev margin xs ys) (ok : Binds P codes path) (valid : P env) (hit : x ∈ ys) :
    Captured grouped xs P x := by
  let one := fun env prev m xs ys (_ : Rows grouped codes path lines env prev m xs ys) => P env → x ∈ ys → Captured grouped xs P x
  let many := fun env names m xs vs ys (_ : Copies grouped codes path lines env names m xs vs ys) =>
    (∀ v ∈ vs, P (env.insertMany (Vive.Surface.Frame.Substitution.columns names v))) → x ∈ ys → Captured grouped xs P x
  refine Rows.rec (motive_1:=one) (motive_2:=many) ?_ ?_ ?_ ?_ ?_ ?_ ?_ plan valid hit
  · intros; simp [one]
  · intro r m env prev tail out aligned _ single _ ih valid hit
    rcases List.mem_append.mp hit with h|h
    · exact ⟨r,.head _,env,m,valid,by omega,by simpa [emittedRows,aligned,single] using h⟩
    · exact (ih valid h).include_ (fun _ m => .tail _ m)
  · intro r m env prev tail body next out aligned _ call cut _ ih valid hit
    rcases List.mem_append.mp hit with h|h
    · obtain ⟨line,part,rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp part with rfl|inside
      · exact ⟨_,.head _,env,m,valid,by omega,by simp [emittedRows,call,members]⟩
      · have deeper := of_decide_eq_true (cut.items _ inside)
        exact ⟨line,.tail _ (cut.source.symm ▸ List.mem_append_left _ inside),env,m,valid,Nat.le_of_lt deeper,
          by simp [emittedRows,Ne.symm (Nat.ne_of_lt deeper),members]⟩
    · exact (ih valid h).include_ (fun _ v => .tail _ (cut.source.symm ▸ List.mem_append_right _ v))
  · intro r m env prev stop key value tail out _ sel _ rest valid hit
    exact (rest (ok _ _ _ _ _ _ valid sel) hit).include_ (fun _ m => .tail _ m)
  · intro r m env prev stop f test tail first body next expanded out _ sel cut _ _ inner rest valid hit
    rcases List.mem_append.mp hit with h|h
    · exact (inner (ok _ _ _ _ _ _ valid sel) h).include_ (fun _ v => .tail _ (List.dropWhile_subset _ (cut.source.symm ▸ List.mem_append_left _ v)))
    · exact (rest valid h).include_ (fun _ v => .tail _ (List.dropWhile_subset _ (cut.source.symm ▸ List.mem_append_right _ v)))
  · intros; simp [many]
  · intro env names values m body rows tail out _ _ left right valid hit
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp valid
    rcases List.mem_append.mp hit with h|h
    · exact left one h
    · exact right more h

theorem spelling (hit : x ∈ (members grouped row).toList) :
    x = row ∨ ∃ cells ⊆ Vive.Source.tokens row.text,
      x = {text := "  " ++ String.intercalate " " cells, origin := {number:=row.origin.number}} := by
  unfold members at hit
  split at hit
  · exact .inl (List.mem_singleton.mp hit)
  · obtain ⟨child,mem,rfl⟩ := List.mem_map.mp hit
    exact .inr ⟨_,(ViveProofs.CodeColumns.Members.origin mem).tokens,rfl⟩

def endRow (n : Nat) := original (n+1) "end"

def intro (file : String) (lines : Array String) (pos : Nat) (row : ExpandedRow) :=
  ∃ types data out, Intro file ((Vive.Source.catalogWords lines[pos]!.toSubstring).drop 1) (Vive.Source.RowHead.begins lines[pos]!.toSubstring ["pub"]) (pos+1) types data out ∧ row ∈ out.toList

theorem row_origin (plan : Expansion path lines pos previous fs books index stop ys) (ok : Binds P index.codes path)
    (valid : P {}) (m : x ∈ ys) :
    intro path lines pos x ∨ (∃ n, n < lines.size ∧ x = endRow n) ∨
      (∃ n rest, Schema (content lines pos n) x rest) ∨
      (∃ j, ∃ hj : j < lines.size, ∃ env margin, P env ∧
        ∃ original ∈ (emittedRows ((Vive.Surface.Frame.CodeProjection.rawHeader lines pos).head? != some "table") {text:=lines[j],origin:={number:=j+1}} margin env).toList, Piece ((Vive.Surface.Frame.CodeProjection.rawHeader lines pos).head? != some "table") path index.codes original x) := by
  obtain ⟨n,schema,rest,expanded,entries,head,_,live,_,slice,_,_,_,rows,order,title,rfl⟩ := plan
  rw [List.mem_append] at m
  rcases m with pre|data
  · exact .inl ⟨_,_,_,title,pre⟩
  have parts : (x = schema ∧ Schema (content lines pos n) schema rest) ∨
      x ∈ entries.toList ∨ (n < lines.size ∧ x = endRow n) := by
    unfold dataRows at data
    by_cases layout : (layoutAt lines pos).isSome
    · rw [if_pos layout] at data
      exact .inr (.inl data)
    · rw [if_neg layout] at data
      simp only [Array.push_toList,Array.toList_append,List.mem_append,List.mem_singleton] at data
      rcases data with (hd|entry)|end_
      · have eq : x = schema := by
          unfold headerRows at hd
          split at hd <;> simpa using hd
        exact .inl ⟨eq,slice⟩
      · exact .inr (.inl entry)
      · exact .inr (.inr ⟨by simpa [resume,layout] using live,end_⟩)
  rcases parts with ⟨eq,_⟩ | entry | ⟨bound,end_⟩
  · exact .inr (.inr (.inl ⟨n,rest,eq.symm ▸ slice⟩))
  · have here : x ∈ expanded := by
      split at order
      · exact order.1.mem_iff.mp entry
      · rwa [order] at entry
    obtain ⟨raw,prepared,rows,spliced,rfl⟩ := rows
    obtain ⟨old,before,derived⟩ := materialized spliced here
    obtain ⟨r,found,env,margin,scope,_,eq⟩ := origin rows ok valid before
    obtain ⟨i,hi,rfl⟩ := member (slice.candidate found)
    exact .inr (.inr (.inr ⟨i,hi,env,_,scope,old,eq,derived⟩))
  · exact .inr (.inl ⟨n,bound,end_⟩)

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
