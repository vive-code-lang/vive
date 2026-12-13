-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Blocks
import ViveProofs.Parser.Layout.Static.Elements

/-! Static expansion preserves the authored line and ordinal of each
    source site and translates columns towards the enclosing scope.
    Synthetic braces originate at the family directive itself. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface

private theorem earlier {ts : Array Token} (live : i+1 < ts.size) : ts[i]! ∈ ts.toList.dropLast := by
  have pos : i < ts.pop.size := by simp; omega
  have mem := Array.getElem_mem (xs:=ts.pop) pos
  rw [←Array.toList_pop,Array.mem_toList_iff,getElem!_pos _ _ (by omega)]
  simpa [Array.getElem_pop] using mem

private theorem placed (live : i+1 < ts.size) : Origin ts.toList.dropLast (anchor ts i levels) :=
  ⟨_,earlier live,rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

private theorem slice {ts : Array Token} (h : first < last → last < ts.size) :
    Traced ts.toList.dropLast (ts.extract first last).toList := by
  intro t mem
  obtain ⟨j,inside,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
  rw [Array.getElem_extract] at eq
  rw [Array.size_extract] at inside
  have live : first + j + 1 < ts.size := by have := h (by omega); omega
  have present := earlier live
  rw [getElem!_pos _ _ (by omega),eq] at present
  exact ⟨t,present,.refl⟩

private theorem parents (h : Selected codes path ts i (.family f) first body) :
    Traced ts.toList.dropLast (pattern ts i levels f first body codes.sites).origins :=
  Traced.cons (placed h.live) (slice h.bounds.2.2)

private theorem copied (live : i+1 < ts.size) : Traced ts.toList.dropLast (copiedRow ts i levels).toList := by
  have last := (complete (ts:=ts) (i:=i) (by omega)).bound
  have prior := slice (first:=i) fun _ => last
  unfold copiedRow Frame.Logical.Static.written
  dsimp only
  split
  · exact prior
  · apply prior.trans
    intro t mem
    rw [Array.toList_map] at mem
    obtain ⟨raw,ok,rfl⟩ := List.mem_map.mp mem
    exact ⟨raw,ok,rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

private theorem scopeMarker (p : Pattern) (text : String) : Origin p.origins (p.anchor.toSite.token text) :=
  ⟨_,.head _,rfl,rfl,Nat.le_refl _,.inr rfl⟩

private theorem copiedBody_sites (body : Array Token) :
    Traced body.toList.dropLast
      (Frame.Logical.Static.copiedBody outer line n body).toList.dropLast := by
  unfold Frame.Logical.Static.copiedBody
  split
  · exact Traced.refl
  · intro t mem
    rw [Array.toList_map, ←List.map_dropLast] at mem
    obtain ⟨src,h,rfl⟩ := List.mem_map.mp mem
    unfold Frame.Logical.Static.copyToken
    split
    · exact ⟨src,h,rfl,rfl,Nat.le_refl _,.inr rfl⟩
    · refine ⟨src,h,rfl,rfl,Nat.le_refl _,.inl ?_⟩
      cases role : src.role <;> simp [Token.constructorName,role]

private theorem enclosed (h : Pattern.Binds p row made)
    (nested : Traced (made.push p.marker).toList.dropLast body.toList.dropLast) :
    Traced p.origins (p.block codes n body) := by
  have more : Traced p.origins body.toList.dropLast := h.traced.trans (by simpa using nested)
  have last (text : String) : Traced p.origins [p.anchor.toSite.token text] :=
    Traced.cons (scopeMarker p text) (by simp [Traced])
  have fresh := more.trans (copiedBody_sites (outer:=p.outer codes) (line:=p.anchor.line) (n:=n) body)
  unfold Pattern.block
  dsimp only
  split
  · exact fresh.append (last "\n")
  · exact Traced.cons (scopeMarker p "<indent>") (fresh.append (last "<dedent>"))

theorem Expansion.traced (h : Expansion codes path ts out) : Traced ts.toList.dropLast out.toList.dropLast := by
  refine @Expansion.rec
    (fun _ _ ts out _ => Traced ts.toList.dropLast out.toList.dropLast)
    (fun _ _ ts _ _ xs _ => Traced ts.toList.dropLast xs.dropLast)
    (fun _ _ p _ xs _ => Traced p.origins xs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ h
  · intros; exact Traced.refl
  · intros; assumption
  · intros; simp [Traced]
  · intro i ts _ _ levels row xs live _ read rest ih
    rw [List.dropLast_append_of_ne_nil rest.nonempty]
    exact ((copied live).trans (Elements.sites read)).append ih
  · intros; assumption
  · intros; assumption
  · intro _ _ ts i f first area levels chunks xs sel _ tail copied after
    rw [List.dropLast_append_of_ne_nil tail.nonempty]
    exact ((parents sel).trans copied).append after
  · intros; simp [Traced]
  · intro _ row _ body p rows xs made bind _ _ inner more
    exact (enclosed bind inner).append more

private theorem splitEnd (xs : List Token) : xs.dropLast ++ xs.getLast?.toList = xs := by
  by_cases empty : xs = []
  · simp [empty]
  · rw [List.getLast?_eq_getLast empty]
    exact List.dropLast_concat_getLast empty

theorem Expansion.all (h : Expansion codes path ts out) : Traced ts.toList out.toList := by
  have last : out.toList.getLast? = ts.toList.getLast? := by simpa using h.terminal
  intro t mem
  rw [←splitEnd out.toList,last] at mem
  rcases List.mem_append.mp mem with earlier | end_
  · obtain ⟨u,hit,loc⟩ := h.traced t earlier
    rw [←splitEnd ts.toList]
    exact ⟨u,List.mem_append_left _ hit,loc⟩
  · rw [←splitEnd ts.toList]
    exact ⟨t,List.mem_append_right _ end_,.refl⟩

end ViveProofs.Parser.Layout.Static
