-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Framed

/-! Relate a list of physical words to terminals of the clause
    vocabulary. A clause can combine adjacent words. A word can
    itself contain several terminals whose spelling reconstructs
    the word, as with punctuation in a type or call. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rules Rule)
open Types (Each)

def Aligned (ws : List String) (ts : List (List String)) :=
  ∃ parts, Each Spells ws parts ∧ parts.flatten = ts.flatten

def Represented (g : Rules) (r : Rule) (ws : List String) :=
  ∃ ts, Aligned ws ts ∧ Grouped g r ts

namespace Represented

theorem ofGroups (read : Grouped g r groups) : Represented g r groups.flatten :=
  ⟨_,⟨_,atoms_spec _⟩,read⟩

theorem ofWords (read : Written g r ws) : Represented g r ws :=
  let ⟨ts,words,derives⟩ := read
  ⟨_,⟨ts,words,(atoms_spec _).2.symm⟩,grouped derives⟩

theorem join (x : Aligned xs as_) (y : Aligned ys bs_) : Aligned (xs ++ ys) (as_ ++ bs_) := by
  obtain ⟨ts,a,e⟩ := x
  obtain ⟨us,b,f⟩ := y
  exact ⟨ts ++ us,Written.join a b,by simp [e,f]⟩

theorem seq (a : Represented g r xs) (b : Represented g s ys) : Represented g (.seq r s) (xs ++ ys) := by
  obtain ⟨_,x,m⟩ := a; obtain ⟨_,y,n⟩ := b
  exact ⟨_,join x y,.seq m n⟩

theorem ref (hit : g.lookup k = some r) (a : Represented g r xs) : Represented g (.ref k) xs :=
  let ⟨_,spelling,d⟩ := a
  ⟨_,spelling,.ref hit d⟩

theorem left (a : Represented g r xs) : Represented g (.alt r s) xs :=
  let ⟨_,spelling,d⟩ := a
  ⟨_,spelling,.left d⟩

theorem repeated (lines : List α) (f : α → List String) (items : ∀ x ∈ lines, Represented g r (f x)) :
    Represented g (.many r) (lines.flatMap f) := by
  induction lines with
  | nil => exact ofWords Written.nil
  | cons hd tail ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp items
    obtain ⟨_,x,m⟩ := a; obtain ⟨_,y,n⟩ := ih b
    exact ⟨_,join x y,.more m n⟩

end Represented
end ViveProofs.CoreSyntax.Ebnf
