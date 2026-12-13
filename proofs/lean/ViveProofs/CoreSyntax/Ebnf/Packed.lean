-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Words
import ViveProofs.Grammar.Shapes
import ViveProofs.Text.Join

/-! Several adjacent EBNF terminals can spell one physical token.
    Packing concatenates the terminal spellings without a separator. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)

def pack (xs : List String) := String.mk (xs.flatMap String.toList)

@[simp] theorem pack_nil : pack [] = "" := rfl

@[simp] theorem pack_one (w : String) : pack [w] = w := by
  apply String.ext; simp [pack]

@[simp] theorem pack_append (xs ys : List String) : pack (xs ++ ys) = pack xs ++ pack ys := by
  apply String.ext; simp [pack,String.data_append]

def Packed (g : Rules) (term : Rule) (s : String) := ∃ ws, Accepts g term ws ∧ s = pack ws

namespace Packed

theorem grant (p : Packed g shape s) (link : Grammar.Grants g name shape) : Packed g (.ref name) s :=
  let ⟨ws,d,e⟩ := p
  ⟨ws,link vocabulary d,e⟩

theorem ref_iff (found : g.lookup name = some shape) : Packed g (.ref name) s ↔ Packed g shape s := by
  simp only [Packed,reference found]

theorem lit (s : String) : Packed g (.literal s) s := ⟨[s],literal_iff.mpr rfl,(pack_one s).symm⟩

theorem lit_iff : Packed g (.literal s) text ↔ text = s := by simp [Packed,literal_iff]

theorem alt_iff : Packed g (.alt x y) s ↔ Packed g x s ∨ Packed g y s := by
  constructor
  · rintro ⟨_,d,e⟩
    rcases choice.mp d with a | b
    · exact .inl ⟨_,a,e⟩
    · exact .inr ⟨_,b,e⟩
  · rintro (⟨_,a,e⟩ | ⟨_,b,e⟩)
    · exact ⟨_,.left a,e⟩
    · exact ⟨_,.right b,e⟩

theorem name (valid : Header.Name n) : Packed g (.token "NAME") n :=
  ⟨[n],name_iff.mpr ⟨n,rfl,valid⟩,(pack_one n).symm⟩

theorem symbol (valid : Header.Symbol n) : Packed g (.token "SYMBOL") n :=
  ⟨[n],symbol_iff.mpr ⟨n,rfl,valid⟩,(pack_one n).symm⟩

theorem num (h : Text.Natural s n) : Packed g (.token "NAT") s :=
  ⟨[s],number_iff.mpr ⟨s,n,rfl,h⟩,(pack_one s).symm⟩

theorem seq (h : Packed g x a) (k : Packed g y b) : Packed g (.seq x y) (a ++ b) := by
  obtain ⟨_,d,rfl⟩ := h; obtain ⟨_,e,rfl⟩ := k
  exact ⟨_,.seq d e,(pack_append ..).symm⟩

theorem absent : Packed g (.optional t) "" := ⟨[],.absent,rfl⟩
theorem present (h : Packed g t a) : Packed g (.optional t) a :=
  let ⟨ws,d,e⟩ := h
  ⟨ws,.present d,e⟩

theorem seq_iff : Packed g (.seq a b) s ↔ ∃ x y, s = x ++ y ∧ Packed g a x ∧ Packed g b y := by
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨xs,ys,rfl,l,r⟩ := sequence.mp h
    exact ⟨pack xs,pack ys,pack_append ..,⟨_,l,rfl⟩,⟨_,r,rfl⟩⟩
  · rintro ⟨_,_,rfl,h,k⟩; exact h.seq k

theorem optional_iff : Packed g (.optional a) s ↔ s = "" ∨ Packed g a s := by
  constructor
  · rintro ⟨_,h,rfl⟩
    rcases optional.mp h with rfl | d
    · exact .inl rfl
    · exact .inr ⟨_,d,rfl⟩
  · rintro (rfl | d)
    · exact absent
    · exact d.present

theorem nil : Packed g (.many t) "" := ⟨[],.nil,rfl⟩
theorem more (h : Packed g x a) (k : Packed g (.many x) b) : Packed g (.many x) (a ++ b) := by
  obtain ⟨_,d,rfl⟩ := h; obtain ⟨_,e,rfl⟩ := k
  exact ⟨_,.more d e,(pack_append ..).symm⟩

theorem list (sep : String) (full : items ≠ []) (all : ∀ s ∈ items, Packed g t s) :
    Packed g (.seq t (.many (.seq (.literal sep) t))) (String.intercalate sep items) := by
  induction items with
  | nil => contradiction
  | cons x xs ih =>
    have first := all x (by simp)
    by_cases empty : xs = []
    · subst xs
      change Packed g _ x
      simpa using first.seq (nil (t := .seq (.literal sep) t))
    obtain ⟨_,rest,eq⟩ := ih empty (fun s m => all s (List.mem_cons_of_mem x m))
    obtain ⟨ys,zs,rfl,d,ds⟩ := sequence.mp rest
    have h : Packed g t (pack ys) := ⟨_,d,rfl⟩
    have k : Packed g (.many (.seq (.literal sep) t)) (pack zs) := ⟨_,ds,rfl⟩
    rw [Text.intercalate_cons _ _ _ empty,eq,pack_append]
    simpa [String.append_assoc] using first.seq (((lit sep).seq h).more k)

end Packed
end ViveProofs.CoreSyntax.Ebnf
