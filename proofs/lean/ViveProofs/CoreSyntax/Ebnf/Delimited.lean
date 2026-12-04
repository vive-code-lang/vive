-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Parts

/-! Within one physical word, a separated EBNF list identifies
    its exact fields when the separator is excluded from each
    field. The first field can use its own lexical class. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Text (Delimited)

def separated (sep : Char) (first rest : Rule) :=
  Rule.seq first (.many (.seq (.literal (String.singleton sep)) rest))

namespace Packed

theorem atomic : Packed g (.token cls) s ↔ vocabulary.token cls s := by
  constructor
  · rintro ⟨_,p,rfl⟩
    obtain ⟨w,rfl,h⟩ := token_iff.mp p
    simpa
  · intro h
    exact ⟨[s],.token h,(pack_one s).symm⟩

theorem association : Packed g (.seq a (.seq b c)) s ↔ Packed g (.seq (.seq a b) c) s := by
  simp only [seq_iff]
  constructor
  · rintro ⟨_,_,rfl,ok,_,_,rfl,mid,last⟩
    exact ⟨_,_,(String.append_assoc ..).symm,⟨_,_,rfl,ok,mid⟩,last⟩
  · rintro ⟨_,_,rfl,⟨_,_,rfl,ok,mid⟩,last⟩
    exact ⟨_,_,String.append_assoc ..,ok,_,_,rfl,mid,last⟩

def Excludes (g : Rules) (r : Rule) (sep : Char) := ∀ s, Packed g r s → sep ∉ s.toList

private theorem fields (clean : Excludes g item sep) (hd : String) (first : sep ∉ hd.toList)
    (p : Packed g (.many (.seq (.literal (String.singleton sep)) item)) tail) :
    ∃ words, Delimited sep (hd ++ tail).toList (hd :: words) ∧ ∀ w ∈ words, Packed g item w := by
  obtain ⟨ts,stream,rfl⟩ := p
  obtain ⟨_,blocks,rfl,rfl,valid⟩ := repeated.mp stream
  clear stream
  induction blocks generalizing hd with
  | nil =>
    refine ⟨[],?_,by simp⟩
    simpa [pack] using Delimited.last first
  | cons part rest ih =>
    obtain ⟨h,others⟩ := List.forall_mem_cons.mp valid
    obtain ⟨_,rfl,elem⟩ := keyword.mp h
    have block : Packed g item (pack _) := ⟨_,elem,rfl⟩
    obtain ⟨tail,d,forms⟩ := ih _ (clean _ block) others
    refine ⟨_ :: tail,?_,List.forall_mem_cons.mpr ⟨block,forms⟩⟩
    simpa [pack,String.singleton,String.toList] using Delimited.more first d

theorem separated_iff (a : Excludes g head sep) (b : Excludes g item sep) :
    Packed g (separated sep head item) s ↔
      ∃ hd words, Delimited sep s.toList (hd::words) ∧ Packed g head hd ∧ ∀ w ∈ words, Packed g item w := by
  constructor
  · intro p
    obtain ⟨hd,_,rfl,h,ps⟩ := seq_iff.mp p
    obtain ⟨ws,d,hs⟩ := fields b hd (a _ h) ps
    exact ⟨hd,ws,d,h,hs⟩
  · rintro ⟨hd,ws,d,h,ps⟩
    have eq : s = String.intercalate (String.singleton sep) (hd::ws) := d.join.symm
    rw [eq]
    unfold separated
    by_cases e : ws = []
    · subst ws
      change Packed g _ hd
      simpa using h.seq (nil (t := .seq (.literal (String.singleton sep)) item))
    obtain ⟨x,y,eq,ok,rest⟩ := seq_iff.mp (list (String.singleton sep) e ps)
    rw [Text.intercalate_cons _ _ _ e,eq]
    simpa [String.append_assoc] using h.seq (((lit (String.singleton sep)).seq ok).more rest)

theorem delimited_iff (a : Excludes g item sep) :
    Packed g (separated sep item item) s ↔ ∃ ws, Delimited sep s.toList ws ∧ ∀ w ∈ ws, Packed g item w := by
  rw [separated_iff a a]
  constructor
  · rintro ⟨hd,ws,d,h,ps⟩
    exact ⟨_,d,List.forall_mem_cons.mpr ⟨h,ps⟩⟩
  · rintro ⟨ws,d,ps⟩
    cases ws with
    | nil => exact (d.nonempty rfl).elim
    | cons hd ws => exact ⟨hd,ws,d,List.forall_mem_cons.mp ps⟩

theorem divides (a : Excludes g first sep) (b : Excludes g last sep) :
    Packed g (.seq first (.seq (.literal (String.singleton sep)) last)) s ↔
      ∃ x y, Delimited sep s.toList [x,y] ∧ Packed g first x ∧ Packed g last y := by
  simp only [seq_iff,lit_iff]
  constructor
  · rintro ⟨_,_,rfl,ok,_,_,rfl,rfl,yes⟩
    exact ⟨_,_,Delimited.two.mpr ⟨by simp [String.toList,String.singleton],a _ ok,b _ yes⟩,ok,yes⟩
  · rintro ⟨x,y,e,h,k⟩
    exact ⟨x,_,String.ext (by simpa [String.toList,String.singleton] using (Delimited.two.mp e).1),h,_,y,rfl,rfl,k⟩

end Packed
end ViveProofs.CoreSyntax.Ebnf
