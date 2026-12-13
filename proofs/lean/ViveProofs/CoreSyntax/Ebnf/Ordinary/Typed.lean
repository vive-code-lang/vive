-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Items
import ViveProofs.CoreSyntax.Ebnf.Blocks

/-! Each written group in a parenthesized header ends in a typed
    name. Keep the original word boundaries and vacancy suffixes. -/
namespace ViveProofs.CoreSyntax.Ebnf.Ordinary
open Grammar (Rules)
open Grammar.Rule (literal ref many)
open Vive.Source.Signature (groupWords)
open Vive.Source (Field)

theorem groupWords_pack (w : String) : pack (groupWords w) = w :=
  congrArg String.mk (Header.Commas.restore w)

private theorem split_blocks (ws : List String) : Blocks ws (ws.flatMap groupWords) :=
  ⟨ws.map groupWords,by simp [List.map_map,Function.comp_def,groupWords_pack],rfl⟩

private theorem flag (b : Bool) (w : String) :
    Accepts g (.optional (literal w)) (if b then [w] else []) := by
  cases b
  · exact .absent
  · exact .present (literal_iff.mpr rfl)

private theorem earlier (slot : Header.SlotName w n v) : Packed g prefixName w := by
  refine ⟨[n] ++ (if v then ["?"] else []),.seq (name_iff.mpr ⟨_,rfl,slot.1⟩) (flag v "?"),?_⟩
  apply String.ext
  cases v <;> simpa [pack,Header.vacancy] using slot.2

private theorem last (closed : Header.Annotated w) (slot : Header.EntryItem w role (.slot f))
    (ok : Allowed (.slot f)) (sep : Bool) :
    ∃ ts, Blocks (w :: Header.comma sep) ts ∧ Accepts g typedName ts := by
  obtain ⟨n,t,v,known,src,eq⟩ := Header.typed_source closed slot
  have ty := declared (eq ▸ ok)
  let ts := [n] ++ (if v then ["?"] else []) ++ [":"] ++ [t]
  have printed : w = pack ts := by
    apply String.ext
    cases v <;> simpa [ts,pack,Header.vacancy] using src
  rw [printed]
  refine ⟨ts ++ Header.comma sep,(Blocks.packed ts).append (Blocks.plain _),?_⟩
  simp only [ts,List.append_assoc]
  exact .seq (name_iff.mpr ⟨_,rfl,known⟩) (.seq (flag v "?")
    (.seq (literal_iff.mpr rfl) (.seq (typeWord_token.mpr ⟨_,rfl,ty⟩) (flag sep ","))))

private def Groups (g : Rules) := Accepts g (many (ref "typed-slot-group"))

private def Pending (g : Rules) (xs : List String) := ∃ names final rest,
  xs = names ++ final ++ rest ∧ Accepts g (many prefixName) names ∧ Accepts g typedName final ∧ Groups g rest

private theorem Pending.finish (h : Pending g xs) (link : Syntax g) (lead : Accepts g groupMode prefix_) :
    Groups g (prefix_ ++ xs) := by
  obtain ⟨names,final,rest,rfl,first,final_,more⟩ := h
  have grp : Accepts g slotGroup (prefix_ ++ (names ++ final)) := .left (.seq lead (.seq first final_))
  rw [←List.append_assoc]
  exact .more (.ref link.rules.slotGroup grp) more

private theorem Pending.share (h : Pending g xs) (pre : Accepts g prefixName ns) : Pending g (ns ++ xs) := by
  obtain ⟨names,final,rest,rfl,first,item,more⟩ := h
  exact ⟨ns ++ names,final,rest,by simp,.more pre first,item,more⟩

private def Follows (g : Rules) (pending : Option Vive.Source.SlotMode) (xs : List String) :=
  if pending.isSome then Pending g xs else Groups g xs

private theorem Pending.follows (s : Syntax g) (p : Pending g xs) (mode : Option Vive.Source.SlotMode) : Follows g mode xs := by
  cases mode
  · exact p.finish s .absent
  · exact p

private theorem alternatives (link : Syntax g) (slot : Header.EntryItem w role f) (ok : Allowed f) :
    (∃ arg, f = Field.slot arg) ∨ (role = .place ∧ Packed g special w ∧ ∀ arg, f ≠ .slot arg) := by
  cases slot with
  | bare => exact .inl ⟨_,rfl⟩
  | typed => unfold Header.typed; split <;> exact .inl ⟨_,rfl⟩
  | capability => exact .inr ⟨rfl,link.special_iff.mpr (.inr ok),by simp⟩
  | group => exact .inr ⟨rfl,link.special_iff.mpr (.inl ok),by simp⟩

private theorem groups (link : Syntax g) (h : Header.TypedEntry mode ws fs)
    (ok : ∀ f ∈ fs, Allowed f) (shared : mode = some .place → ∃ arg, fs.head? = some (.slot arg)) :
    ∃ ts, Blocks ws ts ∧ Follows g mode ts := by
  induction h with
  | done => exact ⟨[],Blocks.plain _,.nil⟩
  | @marked w _ _ _ key _ ih =>
    obtain ⟨ts,spell,p⟩ := ih ok (by cases key <;> simp)
    have lead : Accepts g groupMode [w] := by
      cases key
      · exact .present (.left (literal_iff.mpr rfl))
      · exact .present (.right (.left (literal_iff.mpr rfl)))
      · exact .present (.right (.right (literal_iff.mpr rfl)))
    exact ⟨_,(Blocks.plain [w]).append spell,Pending.finish p link lead⟩
  | share _ name _ ih =>
    obtain ⟨_,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨ts,spell,p⟩ := ih rest (fun _ => ⟨_,rfl⟩)
    obtain ⟨ns,pre,rfl⟩ := earlier (g := g) name
    exact ⟨_,(Blocks.packed ns).append spell,Pending.follows link (Pending.share p pre) _⟩
  | @typed w f _ _ mode closed slot sep _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨ts,spell,more⟩ := ih rest (by simp)
    rcases alternatives link slot first with ⟨_,rfl⟩ | ⟨role,⟨ns,form,rfl⟩,other⟩
    · obtain ⟨_,written,final⟩ := last (g := g) closed slot first sep
      exact ⟨_,written.append spell,Pending.follows link ⟨[],_,_,rfl,.nil,final,more⟩ _⟩
    · have fresh : mode = none := by
        cases mode with
        | none => rfl
        | some m =>
          cases role
          obtain ⟨arg,eq⟩ := shared rfl
          exact (other arg (Option.some.inj eq)).elim
      subst mode
      have grp : Accepts g slotGroup (ns ++ Header.comma sep) := .right (.seq form (flag sep ","))
      exact ⟨_,((Blocks.packed ns).append (Blocks.plain _)).append spell,
        .more (.ref link.rules.slotGroup grp) more⟩

theorem Syntax.entry (s : Syntax g) (h : (c : Segments).Entry fs) (ok : ∀ f ∈ fs, Allowed f) :
    Written g entryClause c.inputs := by
  unfold Segments.Entry at h
  unfold Segments.inputs
  split at h
  · rename_i typed
    rw [if_pos typed]
    obtain ⟨ts,spell,accepted⟩ := groups s h.slots ok (by simp)
    obtain ⟨parts,original,rfl⟩ := (split_blocks c.entry).trans spell
    rw [←original]
    exact ((Written.lit "(").seq ((Written.ofParts accepted).seq (Written.lit ")"))).right
  · rename_i typed
    rw [if_neg typed]
    exact ((Written.lit "in").seq (s.inputs h ok)).left

end ViveProofs.CoreSyntax.Ebnf.Ordinary
