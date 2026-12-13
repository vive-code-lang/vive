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
open Vive.Surface.Frame.CodeProjection (indent members bindMore)
open Vive.Surface.Frame.FamilyPass (original)
namespace Projection

def Preserves (P : Env → Prop) (env : Env) : Vive.Surface.Frame.FamilyDirective.Action → Prop
  | .binding key value => P (env.insert key value)
  | .rows f _ => ∀ vs ∈ f.rows.toList, P (env.insertMany (Vive.Surface.Frame.Substitution.columns f.names vs))

def Binds (P : Env → Prop) (codes : Vive.Surface.Frame.Codes) (path : String) :=
  ∀ lines r env prev stop d, P env → Choice codes path lines r env prev (some (stop,d)) → Preserves P env d

/-- A supplied physical row keeps its substitution. A projected member
    shares cells only with operands from the same source and scope. -/
def Entry (source : ExpandedRow → Prop) (grouped : Bool) (row : ExpandedRow) (margin : Nat) (env : Env)
    (x : ExpandedRow) :=
  let bound := boundRow margin env row
  x = bound ∨ ∃ more : List ExpandedRow, (∀ r ∈ more, source r) ∧ indent row = margin ∧
    ¬Vive.Surface.Frame.FamilyFragment.invokes bound ∧ x ∈ (members grouped bound (more.map (bindMore margin env))).toList

theorem Entry.include_ (h : Entry src grouped row margin env x) (all_ : ∀ r, src r → dest r) :
    Entry dest grouped row margin env x := by
  rcases h with eq|⟨more,part,same⟩
  · exact .inl eq
  · exact .inr ⟨more,fun r m => all_ _ (part r m),same⟩

def Captured (grouped : Bool) (before : List ExpandedRow) (P : Env → Prop) (x : ExpandedRow) :=
  ∃ row ∈ before, ∃ env margin, P env ∧ margin ≤ indent row ∧ Entry (· ∈ before) grouped row margin env x

theorem Captured.include_ (h : Captured grouped xs P r) (all_ : ∀ x ∈ xs, x ∈ ys) : Captured grouped ys P r := by
  obtain ⟨x,mem,env,m,ok,fit,entry⟩ := h
  exact ⟨x,all_ _ mem,env,m,ok,fit,entry.include_ all_⟩

theorem origin (plan : Rows grouped codes path lines sites env prev margin xs ys) (ok : Binds P codes path) (valid : P env) (hit : x ∈ ys) :
    Captured grouped xs P x := by
  let one := fun env prev m xs ys (_ : Rows grouped codes path lines sites env prev m xs ys) => P env → x ∈ ys → Captured grouped xs P x
  let many := fun env names m xs vs ys (_ : Copies grouped codes path lines sites env names m xs vs ys) =>
    (∀ v ∈ vs, P (env.insertMany (Vive.Surface.Frame.Substitution.columns names v))) → x ∈ ys → Captured grouped xs P x
  refine Rows.rec (motive_1:=one) (motive_2:=many) ?_ ?_ ?_ ?_ ?_ ?_ plan valid hit
  · intros; simp [one]
  · intro r m env prev tail body next out aligned _ cut _ ih valid hit
    rcases List.mem_append.mp hit with h|h
    · have fromBody (t) (mem : t ∈ body) : t ∈ r::tail :=
        .tail _ (cut.source.symm ▸ List.mem_append_left _ mem)
      unfold payload at h
      dsimp only at h
      split at h
      next call =>
        rcases List.mem_cons.mp h with eq|part
        · exact ⟨r,.head _,env,m,valid,by omega,.inl eq⟩
        · obtain ⟨line,mem,rfl⟩ := List.mem_map.mp part
          exact ⟨line,fromBody _ mem,env,min m (indent line),valid,Nat.min_le_right ..,.inl rfl⟩
      next plain => exact ⟨r,.head _,env,m,valid,by omega,.inr ⟨body,fromBody,aligned,plain,h⟩⟩
    · exact (ih valid h).include_ (fun _ v => .tail _ (cut.source.symm ▸ List.mem_append_right _ v))
  · intro r m env prev stop key value tail out _ sel _ rest valid hit
    exact (rest (ok _ _ _ _ _ _ valid sel) hit).include_ (fun _ m => .tail _ (List.dropWhile_subset _ m))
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

theorem spelling (hit : Entry src grouped row m env x) :
    let head := boundRow m env row
    x = head ∨ ∃ cells : List String,
      (∀ word ∈ cells, word ∈ Vive.Source.tokens head.text ∨
        ∃ r, src r ∧ word ∈ Vive.Source.tokens (bindMore m env r).text) ∧
      x = {text := "  " ++ String.intercalate " " cells, origin := {number:=head.origin.number}} := by
  rcases hit with eq | ⟨args,more,_,_,made⟩
  · exact .inl eq
  unfold members at made
  split at made
  · exact .inl (List.mem_singleton.mp made)
  obtain ⟨child,mem,rfl⟩ := List.mem_map.mp made
  right
  refine ⟨_,?_,rfl⟩
  have sub : child.words ⊆ (boundRow m env row :: args.map (bindMore m env)).flatMap (fun r => Vive.Source.tokens r.text) := by
    split at mem
    · exact (ViveProofs.CodeColumns.Members.origin mem).tokens
    · cases List.mem_singleton.mp mem; exact List.Subset.refl _
  intro w token
  obtain ⟨r,part,word⟩ := List.mem_flatMap.mp (sub token)
  rcases List.mem_cons.mp part with rfl|part
  · exact .inl word
  obtain ⟨a,at_,rfl⟩ := List.mem_map.mp part
  exact .inr ⟨a,more _ at_,word⟩

def Authored (lines : Array String) (r : ExpandedRow) :=
  ∃ i, ∃ hi : i < lines.size, r = original (i+1) lines[i]

def intro (file : String) (lines : Array String) (pos : Nat) (row : ExpandedRow) :=
  ∃ data out, Intro file ((Vive.Source.catalogWords lines[pos]!.toSubstring).drop 1) (Vive.Source.RowHead.begins lines[pos]!.toSubstring ["pub"]) (pos+1) data out ∧ row ∈ out.toList

theorem row_origin (plan : Expansion path lines pos previous fs books index stop ys) (ok : Binds P index.codes path)
    (valid : P {}) (m : x ∈ ys) :
    intro path lines pos x ∨
      (∃ n rest, Schema (content lines pos n) x rest) ∨
      (∃ j, ∃ hj : j < lines.size, ∃ env margin, P env ∧
        ∃ raw, Entry (Authored lines) ((Vive.Surface.Frame.CodeProjection.rawHeader lines pos).head? != some "table")
          {text:=lines[j],origin:={number:=j+1}} margin env raw ∧ Piece ((Vive.Surface.Frame.CodeProjection.rawHeader lines pos).head? != some "table") path index.codes raw x) := by
  obtain ⟨n,schema,rest,expanded,entries,head,_,live,_,slice,_,_,_,rows,order,title,rfl⟩ := plan
  rw [List.mem_append] at m
  rcases m with pre|data
  · exact .inl ⟨_,_,title,pre⟩
  have parts : x = schema ∨ x ∈ entries.toList := by
    unfold dataRows at data
    by_cases layout : (layoutAt lines pos).isSome
    · rw [if_pos layout] at data
      exact .inr data
    · rw [if_neg layout,Array.toList_append,List.mem_append] at data
      rcases data with hd|entry
      · left
        unfold headerRows at hd
        split at hd <;> simpa using hd
      · exact .inr entry
  rcases parts with eq | entry
  · exact .inr (.inl ⟨n,rest,eq.symm ▸ slice⟩)
  · have here : x ∈ expanded := by
      split at order
      · exact order.1.mem_iff.mp entry
      · rwa [order] at entry
    obtain ⟨raw,prepared,rows,spliced,rfl⟩ := rows
    obtain ⟨old,before,derived⟩ := materialized spliced here
    obtain ⟨r,found,env,margin,scope,_,eq⟩ := origin rows ok valid before
    obtain ⟨i,hi,rfl⟩ := member (slice.candidate found)
    exact .inr (.inr ⟨i,hi,env,_,scope,old,eq.include_ (fun _ hit => member (slice.candidate hit)),derived⟩)

theorem intro_site (h : intro path lines pos row) : row.origin = {number:=pos+1} := by
  obtain ⟨data,rs,title,mem⟩ := h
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
