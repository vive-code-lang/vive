-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Blocks
import ViveProofs.Parser.Layout.Static.Elements

/-! Static expansion preserves the authored line and ordinal of each
    source site and translates columns towards the enclosing scope.
    Synthetic braces originate at the family directive itself. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface

private theorem placed (live : i+1 < ts.size) : Origin ts.toList.dropLast (anchor ts i levels) :=
  ⟨_,earlier live,rfl,rfl,Nat.sub_le _ _,.inl rfl⟩

private theorem parents (h : Selected codes path ts i (.family f) first body) (src : Sourced roots pending ts) :
    Traced roots (pattern pending ts i levels f first body codes).origins := by
  obtain ⟨u,mem,loc⟩ := placed (levels:=levels) h.live
  obtain ⟨t,orig,raw⟩ := src.written u mem
  exact Traced.cons ⟨t,orig,raw.trans loc⟩ (src.part h.bounds.2.2)

private theorem copied (live : i+1 < ts.size) : Traced ts.toList.dropLast (copiedRow ts i levels).toList := by
  have last := (complete (ts:=ts) (i:=i) (by omega)).bound
  exact (slice (first:=i) fun _ => last).trans (dedent_sites _ _)

private theorem scopeMarker (p : Pattern) (text : String) : Origin p.origins (p.anchor.toSite.token text) :=
  ⟨_,.head _,rfl,rfl,Nat.le_refl _,.inr rfl⟩

/-- Copying a worker creates fresh private locals while retaining the
    physical input slot of each inherited role. -/
theorem copied_formal (t : Token) (role : t.role = .privateWord key (some formal)) (ordinary : roleMarker t.text = false) :
    (Frame.Logical.Static.copyToken outer line stamp t).placeKey.text = key := by
  simp [Frame.Logical.Static.copyToken,ordinary,role,Token.placeKey]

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

private theorem enclosed {p : Pattern} (more : Traced p.origins (body : Array Token).toList.dropLast) :
    Traced p.origins (p.block codes n body) := by
  have last (text : String) : Traced p.origins [p.anchor.toSite.token text] :=
    Traced.cons (scopeMarker p text) (by simp [Traced])
  have fresh := more.trans (copiedBody_sites (outer:=p.outer codes) (line:=p.anchor.line) (n:=n) body)
  unfold Pattern.block
  dsimp only
  split
  · exact fresh.append (last _)
  · exact Traced.cons ⟨_,.head _,rfl,rfl,Nat.le_refl _,.inr rfl⟩ (fresh.append (last "<dedent>"))

private theorem rooted (h : Expansion pending codes path ts out) :
    ∀ roots, Sourced roots pending ts → Traced roots out.toList.dropLast := by
  refine @Expansion.rec
    (fun ctx _ _ ts out _ => ∀ roots, Sourced roots ctx ts → Traced roots out.toList.dropLast)
    (fun ctx _ _ ts _ _ xs _ => ∀ roots, Sourced roots ctx ts → Traced roots xs.dropLast)
    (fun _ _ p _ xs _ => Traced p.origins xs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ h
  · intro _ _ _ _ _ _ _ src; exact (src.issued _).written
  · intro _ _ _ _ _ _ _ ih roots src
    exact ih roots (src.issued _)
  · intros; simp [Traced]
  · intro i ts _ levels _ _ row xs live _ read rest _ ih roots src
    rw [List.dropLast_append_of_ne_nil rest.nonempty]
    exact (Elements.sites live src (src.written.trans (copied live)) read).append (ih roots src)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih; exact ih
  · intro _ _ ts i f first area _ levels chunks xs sel _ tail _ emitted after roots src
    rw [List.dropLast_append_of_ne_nil tail.nonempty]
    exact ((parents sel src).trans emitted).append (after roots src)
  · intros; simp [Traced]
  · intro _ _ _ _ _ _ _ _ bind _ _ inner more
    exact (enclosed (inner _ (prepared bind))).append more

theorem Expansion.traced (h : Expansion none codes path ts out) : Traced ts.toList.dropLast out.toList.dropLast :=
  rooted h _ ⟨Traced.refl,by simp⟩

private theorem splitEnd (xs : List Token) : xs.dropLast ++ xs.getLast?.toList = xs := by
  by_cases empty : xs = []
  · simp [empty]
  · rw [List.getLast?_eq_getLast empty]
    exact List.dropLast_concat_getLast empty

theorem Expansion.all (h : Expansion none codes path ts out) : Traced ts.toList out.toList := by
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
