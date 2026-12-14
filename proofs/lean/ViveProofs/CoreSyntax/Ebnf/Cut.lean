-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Capability
import ViveProofs.CoreSyntax.Ebnf.Parts
import ViveProofs.CoreSyntax.Ebnf.FrameSequence

/-! A physical cut packs each named argument, frame reference or
    protocol side into one source word. The dash is an empty cut.
    A parsed protocol cut supplies the side-marker derivations. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (token ref literal many)

def transfer := Rule.alt (token "NAME") (.alt (ref "frame-ref") (token "CUT-CAPABILITY"))

def transferList := Rule.alt (literal "-") (.seq transfer (many transfer))

abbrev CutRule (g : Rules) := g.lookup "cut" = some transferList

namespace CutRule

def Place (w : String) := Header.Name w ∨ FrameRules.RefWords w
def Item (w : String) := Place w ∨ Protocol.CutWord w

theorem item_iff (r : FrameRules g) : Packed g transfer w ↔ Item w := by
  have side {w} : Packed g (token "CUT-CAPABILITY") w ↔ Protocol.CutWord w := by
    constructor
    · rintro ⟨_,read,rfl⟩
      obtain ⟨w,rfl,ok⟩ := side_iff.mp read
      simpa using ok
    · intro ok; exact ⟨[w],side_iff.mpr ⟨w,rfl,ok⟩,(pack_one w).symm⟩
  simp only [transfer,Packed.alt_iff,Packed.identifier,FrameRules.reference_iff r,side,Item,Place,or_assoc]

def Syntax (words : List String) := words = ["-"] ∨ words ≠ [] ∧ ∀ w ∈ words, Item w

def Render (g : Rules) (words terms : List String) :=
  (words = ["-"] ∧ terms = ["-"]) ∨ (words ≠ [] ∧ Parts g transfer words terms)

theorem derive_iff (r : CutRule g) : Accepts g (ref "cut") ws ↔ ∃ words, Render g words ws := by
  rw [reference r,transferList,choice,literal_iff,nonempty_series]
  constructor
  · rintro (h | ⟨w,rest⟩)
    · exact ⟨_,.inl ⟨rfl,h⟩⟩
    · exact ⟨w,.inr rest⟩
  · rintro ⟨_,⟨_,eq⟩ | h⟩
    · exact .inl eq
    · exact .inr ⟨_,h⟩

theorem syntax_iff (r : CutRule g) (f : FrameRules g) :
    (∃ ts, Accepts g (ref "cut") ts ∧ Render g words ts) ↔ Syntax words := by
  constructor
  · rintro ⟨ts,_,⟨h,_⟩ | ⟨ne,shape⟩⟩
    · exact .inl h
    · have p := parts_iff.mp ⟨ts,shape⟩
      exact .inr ⟨ne,fun w m => (item_iff f).mp (p w m)⟩
  · intro h
    have shape : ∃ ts, Render g words ts := by
      rcases h with rfl | ⟨ne,each⟩
      · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨ts,parts⟩ := parts_iff.mpr (fun w m => (item_iff f).mpr (each w m))
        exact ⟨ts,.inr ⟨ne,parts⟩⟩
    obtain ⟨ts,render⟩ := shape
    exact ⟨ts,(derive_iff r).mpr ⟨words,render⟩,render⟩

theorem compatible (bound : Protocol.Cut libs (Call.grants args) policy) (ne : args ≠ [])
    (places : ∀ w ∈ Call.places args, Place w) : Syntax args := by
  right
  refine ⟨ne,fun w member => ?_⟩
  cases m : Call.grant w
  · exact .inl (places w (List.mem_filter.mpr ⟨member,by simp [m]⟩))
  · exact .inr (bound.atom (List.mem_filter.mpr ⟨member,m⟩))

end CutRule
end ViveProofs.CoreSyntax.Ebnf

