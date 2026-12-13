-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Packed
import ViveProofs.CoreSyntax.Ebnf.Names
import ViveProofs.Text.Compact

/-! A physical word can comprise several grammar terminals, as in
    a typed slot. Keep one group per source word and spell it either
    literally or with its internal whitespace removed. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)
open Types (Each)

def Spells (src : String) (ts : List String) := pack ts = src ∨ pack ts = Text.compact src

def Written (g : Rules) (form : Rule) (words : List String) :=
  ∃ parts, Each Spells words parts ∧ Accepts g form parts.flatten

def atoms (words : List String) := words.map fun w => [w]

theorem Written.whole (p : Packed g shape s) : Written g shape [s] := by
  obtain ⟨ws,h,text⟩ := p
  exact ⟨[ws],.cons (.inl text.symm) .nil,by simpa using h⟩

theorem atoms_spec (xs : List String) : Each Spells xs (atoms xs) ∧ (atoms xs).flatten = xs := by
  induction xs with
  | nil => exact ⟨.nil,rfl⟩
  | cons x xs ih =>
    exact ⟨.cons (.inl (pack_one _)) ih.1,congrArg (x :: ·) ih.2⟩

theorem Written.ofWords (a : Accepts g shape words) : Written g shape words := by
  obtain ⟨spell,original⟩ := atoms_spec words
  exact ⟨_,spell,original.symm ▸ a⟩

namespace Written

theorem join (h : Each Spells xs ts) (k : Each Spells ys us) : Each Spells (xs ++ ys) (ts ++ us) := by
  induction h with
  | nil => exact k
  | cons x _ ih => exact .cons x ih

theorem grant (h : Written g shape words) (link : Grammar.Grants g n shape) : Written g (.ref n) words := by
  obtain ⟨_,parts,d⟩ := h
  exact ⟨_,parts,link vocabulary d⟩

theorem one (h : Accepts g shape [s]) : Written g shape [s] :=
  ⟨[[s]],.cons (.inl (pack_one _)) .nil,h⟩

theorem small (p : Packed g shape (Text.compact s)) : Written g shape [s] := by
  obtain ⟨ws,h,text⟩ := p
  exact ⟨[ws],.cons (.inr text.symm) .nil,by simpa using h⟩

theorem lit (w : String) : Written g (.literal w) [w] := one (literal_iff.mpr rfl)
theorem name (h : Header.Name w) : Written g (.token "NAME") [w] := one (name_iff.mpr ⟨_,rfl,h⟩)
theorem symbol (h : Vive.Core.Foreign.isCSymbol w) : Written g (.token "C-SYMBOL") [w] := one (.token h)
theorem linked (h : Header.Symbol w) : Written g (.token "SYMBOL") [w] := one (symbol_iff.mpr ⟨_,rfl,h⟩)

theorem generic (h : Generic w) : Written g (.token "GENERIC-NAME") [w] := one (generic_iff.mpr ⟨_,rfl,h⟩)
theorem num (h : Text.Natural w n) : Written g (.token "NAT") [w] := one (number_iff.mpr ⟨_,n,rfl,h⟩)
theorem nl : Written g (.token "NL") ["\n"] := one (.token (by decide))

theorem seq (h : Written g a xs) (k : Written g b ys) : Written g (.seq a b) (xs ++ ys) := by
  obtain ⟨ts,spell,d⟩ := h
  obtain ⟨us,other,e⟩ := k
  exact ⟨ts ++ us,join spell other,by rw [List.flatten_append]; exact .seq d e⟩

theorem left (h : Written g a xs) : Written g (.alt a b) xs := by
  obtain ⟨_,spell,d⟩ := h
  exact ⟨_,spell,.left d⟩

theorem right (h : Written g b xs) : Written g (.alt a b) xs := by
  obtain ⟨_,spell,d⟩ := h
  exact ⟨_,spell,.right d⟩

theorem present (h : Written g a xs) : Written g (.optional a) xs := by
  obtain ⟨_,spell,d⟩ := h
  exact ⟨_,spell,.present d⟩

theorem absent : Written g (.optional a) [] := ⟨[],.nil,.absent⟩

theorem nil : Written g (.many a) [] := ⟨[],.nil,.nil⟩

theorem more (h : Written g a xs) (k : Written g (.many a) ys) : Written g (.many a) (xs ++ ys) := by
  obtain ⟨ts,spell,d⟩ := h
  obtain ⟨us,other,e⟩ := k
  exact ⟨ts ++ us,join spell other,by rw [List.flatten_append]; exact .more d e⟩

theorem many (h : ∀ w ∈ ws, Written g a [w]) : Written g (.many a) ws := by
  induction ws with
  | nil => exact nil
  | cons x xs ih => exact (h x (.head _)).more (ih fun w m => h w (.tail _ m))

end Written
end ViveProofs.CoreSyntax.Ebnf
