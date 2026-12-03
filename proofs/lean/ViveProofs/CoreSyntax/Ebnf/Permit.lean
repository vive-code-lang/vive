-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Pieces
import ViveProofs.CoreSyntax.Call.PermitSpelling

/-! The Core reference's permit production is a single physical
    word. Effect and field segments use the restricted identifier
    class. The root can be a full name or a decimal index. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (token ref literal)
open Grammar.Lexical (Initial Subsequent)
open Call.Permissions (Segment Spells Root Member)
open Text (Delimited)
open Vive.Core.Effects (parsePermit)

namespace PermitRule
abbrev segment := token "PERMIT-SEGMENT"
abbrev root := Rule.alt (token "NAME") (token "NAT")
abbrev tail_ := Rule.many (.seq (literal ".") segment)
abbrev effect := separated '.' segment segment
abbrev path := separated '.' root segment
def form := Rule.seq segment (.seq tail_ (.seq (literal "@") path))
end PermitRule

abbrev PermitRule (g : Rules) := g.lookup "permit" = some PermitRule.form

namespace PermitRule

def Key (s : String) := Header.Name s ∨ ∃ i, Text.Natural s i

def Word (s : String) := ∃ label key fields, Key key ∧ Spells s label key fields

def Names (names : List String) := ∀ n ∈ names, Header.Name n

theorem segment_iff : Packed g segment s ↔ Segment s := by
  simp only [segment,Packed.atomic,vocabulary,Grammar.Lexical.name_iff,Segment]

theorem key_iff : Packed g root s ↔ Key s := by
  rw [root,Packed.alt_iff,Packed.identifier,Packed.atomic,Key]
  simp only [vocabulary,Option.isSome_iff_exists,Text.toNat_iff]

private theorem segments (bad : ¬Subsequent c false) : Packed.Excludes g segment c :=
  fun _ h => (segment_iff.mp h).excludes bad

private theorem keys (bad : ¬Subsequent c true) : Packed.Excludes g root c := by
  intro _ h
  rcases key_iff.mp h with n | ⟨i,t⟩
  · exact n.excludes bad
  · exact fun m => bad (.inr (.inl (t.digits _ m)))

private theorem dot : Packed.Excludes g segment '.' := segments (by unfold Subsequent Initial; decide)
private theorem dotkey : Packed.Excludes g root '.' := keys (by unfold Subsequent Initial; decide)

private theorem off (first : Packed.Excludes g t '.') (next : Packed.Excludes g t c)
    (bad : ¬Subsequent c false) (different : c ≠ '.') : Packed.Excludes g (separated '.' t segment) c := by
  intro _ h
  obtain ⟨_,_,d,k,ks⟩ := (Packed.separated_iff first dot).mp h
  exact d.excludes different (List.forall_mem_cons.mpr ⟨next _ k, fun x m => segments bad _ (ks x m)⟩)

private theorem labels_iff : Packed g effect s ↔ ∃ ws, Delimited '.' s.toList ws ∧ ∀ w ∈ ws, Segment w := by
  simp only [effect,Packed.delimited_iff dot,segment_iff]

private theorem path_iff : Packed g path s ↔ ∃ k ws, Delimited '.' s.toList (k::ws) ∧ Key k ∧ ∀ w ∈ ws, Segment w := by
  simp only [path,Packed.separated_iff dotkey dot,segment_iff,key_iff]

private theorem pair (r : PermitRule g) : Packed g (ref "permit") s ↔
    ∃ x y, Delimited '@' s.toList [x,y] ∧ Packed g effect x ∧ Packed g path y := by
  have a : ¬Subsequent '@' false := by unfold Subsequent Initial; decide
  have b : ¬Subsequent '@' true := by unfold Subsequent Initial; decide
  rw [Packed.ref_iff r,form,Packed.association]
  exact Packed.divides (off dot (segments a) a (by decide)) (off dotkey (keys b) a (by decide))

theorem syntax_iff (r : PermitRule g) : Packed g (ref "permit") s ↔ Word s := by
  rw [pair r]
  constructor
  · rintro ⟨x,y,d,h,k⟩
    obtain ⟨ls,a,n⟩ := labels_iff.mp h
    obtain ⟨root_,fs,b,i,m⟩ := path_iff.mp k
    exact ⟨x,root_,fs,i,y,ls,d,a,b,n,m⟩
  · rintro ⟨x,k,fs,i,y,ls,d,a,b,n,m⟩
    exact ⟨x,y,d,labels_iff.mpr ⟨ls,a,n⟩,path_iff.mpr ⟨k,fs,b,i,m⟩⟩

def terminals := pieces '@' (pieces '.' Pieces.atom)

theorem preserves : Preserves terminals := Pieces.preserves (Pieces.preserves Pieces.packed)

theorem emits (r : PermitRule g) : Emits terminals g (ref "permit") := by
  intro s h
  obtain ⟨x,y,d,p,q⟩ := (pair r).mp h
  have ids := Pieces.separated dot dot Pieces.atomic Pieces.atomic x p
  have proj := Pieces.separated dotkey dot (Pieces.alternative Pieces.atomic Pieces.atomic) Pieces.atomic y q
  rw [terminals,Pieces.pair d,reference r,form]
  obtain ⟨_,_,eq,a,b⟩ := sequence.mp ids
  rw [eq,List.append_assoc,List.append_assoc]
  exact .seq a (.seq b (.seq (literal_iff.mpr rfl) proj))

theorem terminals_iff (r : PermitRule g) : Accepts g (ref "permit") (terminals s) ↔ Word s :=
  (Pieces.exact_iff preserves (emits r)).trans (syntax_iff r)

theorem comma (r : PermitRule g) : Packed.Excludes g (ref "permit") ',' := by
  have a : ¬Subsequent ',' false := by unfold Subsequent Initial; decide
  have b : ¬Subsequent ',' true := by unfold Subsequent Initial; decide
  intro _ h
  obtain ⟨_,_,d,first,second⟩ := (pair r).mp h
  have f := off dot (segments a) a (by decide) _ first
  have g := off dotkey (keys b) a (by decide) _ second
  exact d.excludes (by decide) (by simpa using And.intro f g)

theorem Word.key (w : Word s) (label_ : Spells s label k fs) : Key k := by
  obtain ⟨_,_,_,valid,h⟩ := w
  exact (h.unique label_).2.1 ▸ valid

theorem member (n : Names names) (h : Member names text p) : Word text := by
  obtain ⟨key,h,i | ⟨_,j,e,_⟩⟩ := h
  · exact ⟨_,_,_,.inr ⟨_,i⟩,h⟩
  · exact ⟨_,_,_,.inl (e ▸ n _ (List.getElem_mem j)),h⟩

theorem resolved_iff (r : PermitRule g) : (Packed g (ref "permit") text ∧ parsePermit names text = .ok p) ↔
    ∃ key, Key key ∧ Spells text p.effect key p.fields ∧ Root names key p.slot := by
  rw [syntax_iff r,Call.Permissions.permit_iff]
  constructor
  · rintro ⟨w,key,s,i⟩; exact ⟨key,w.key s,s,i⟩
  · rintro ⟨key,n,s,i⟩; exact ⟨⟨_,key,_,n,s⟩,key,s,i⟩

end PermitRule
end ViveProofs.CoreSyntax.Ebnf
