-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Transport properties of token sites through lexical rewrites.
    A property can identify a source token at the same physical
    site, including its ordinal. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface

def Sites (p : Site → Prop) (tokens : List Token) := ∀ t ∈ tokens, p t.toSite

namespace Sites

@[simp] theorem nil : Sites p [] := by simp [Sites]
@[simp] theorem cons : Sites p (t :: xs) ↔ p t.toSite ∧ Sites p xs := List.forall_mem_cons
@[simp] theorem append : Sites p (xs ++ ys) ↔ Sites p xs ∧ Sites p ys := List.forall_mem_append
@[simp] theorem stamp (site : Site) (text : String) : (site.token text).toSite = site := rfl

theorem item {ts : Array Token} (h : Sites p ts.toList) (inside : i < ts.size) : p ts[i]!.toSite := by
  rw [getElem!_pos ts i inside]
  exact h _ (Array.mem_toList.mpr (Array.getElem_mem inside))

theorem last {ts : Array Token} (h : Sites p ts.toList) (nonempty : 0 < ts.size) : p ts.back!.toSite :=
  h.item (show ts.size - 1 < ts.size by omega)

theorem extract {ts : Array Token} (h : Sites p ts.toList) (start stop : Nat) : Sites p (ts.extract start stop).toList := by
  intro t mem
  obtain ⟨j,live,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
  rw [Array.getElem_extract] at eq
  rw [←eq]
  exact h _ (Array.mem_toList.mpr (Array.getElem_mem _))

def From (tokens : List Token) (site : Site) := ∃ t ∈ tokens, t.toSite = site
theorem original (ts : List Token) : Sites (From ts) ts := fun t mem => ⟨t,mem,rfl⟩

end Sites
end ViveProofs.Parser.Layout
