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

local infixr:60 " ⋅ " => Rule.seq

def emptyCut := many (token "CUT-CAPABILITY") ⋅ literal "-" ⋅ many (token "CUT-CAPABILITY")

def transfer := Rule.alt (token "NAME") (.alt (ref "frame-ref") (token "CUT-CAPABILITY"))

def transferList := Rule.alt (ref "empty-cut") (.seq transfer (many transfer))

abbrev CutRule (g : Rules) := g.lookup "cut" = some transferList ∧ g.lookup "empty-cut" = some emptyCut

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

def Empty (ws : List String) := ∃ xs ys, ws = xs ++ "-" :: ys ∧
    (∀ w ∈ xs, Protocol.CutWord w) ∧ (∀ w ∈ ys, Protocol.CutWord w)

theorem empty_iff : Accepts g emptyCut ws ↔ Empty ws := by
  have single (vs) : Accepts g (token "CUT-CAPABILITY") vs ↔ ∃ s, Protocol.CutWord s ∧ vs = [s] := by
    rw [side_iff]; simp only [and_comm]
  have sides (us) : Accepts g (many (token "CUT-CAPABILITY")) us ↔ ∀ s ∈ us, Protocol.CutWord s := by
    simpa using series (emit:=fun s => [s]) single (ws:=us)
  simp only [emptyCut,sequence (a := many _),keyword,sides,Empty]
  constructor
  · rintro ⟨xs,_,rfl,l,ys,rfl,r⟩; exact ⟨xs,ys,rfl,l,r⟩
  · rintro ⟨xs,ys,rfl,l,r⟩; exact ⟨xs,_,rfl,l,ys,rfl,r⟩

theorem Empty.places (empty_ : Empty ws) : Call.places ws = ["-"] := by
  obtain ⟨xs,ys,rfl,l,r⟩ := empty_
  have only {as_} (all : ∀ w ∈ as_, Protocol.CutWord w) : Call.places as_ = [] := by
    simp [Call.places]
    intro w mem
    obtain ⟨rest,eq⟩ := (Text.startsWith_iff ..).mp (Protocol.Atom.marked (all _ mem))
    rw [Call.grant,eq]
    rfl
  rw [Call.places,List.filter_append,List.filter_cons]
  change Call.places xs ++ ("-" :: Call.places ys) = ["-"]
  rw [only l,only r]
  rfl

theorem granted_empty (dash : Call.places ws = ["-"]) (sides : ∀ w ∈ Call.grants ws, Protocol.CutWord w) :
    Empty ws := by
  unfold Call.places at dash
  unfold Call.grants at sides
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    cases g : Call.grant w
    · simp [g] at dash
      obtain ⟨rfl,tail⟩ := dash
      refine ⟨[],ws,rfl,by simp,?_⟩
      intro u member
      exact sides u (List.mem_filter.mpr ⟨.tail _ member,tail u member⟩)
    · simp [g] at dash
      rw [List.filter_cons_of_pos g,List.forall_mem_cons] at sides
      obtain ⟨xs,ys,rfl,l,r⟩ := ih dash sides.2
      exact ⟨w::xs,ys,rfl,List.forall_mem_cons.mpr ⟨sides.1,l⟩,r⟩

def Syntax (words : List String) := Empty words ∨ words ≠ [] ∧ ∀ w ∈ words, Item w

def Render (g : Rules) (words terms : List String) :=
  (Empty words ∧ terms = words) ∨ (words ≠ [] ∧ Parts g transfer words terms)

theorem derive_iff (r : CutRule g) : Accepts g (ref "cut") ws ↔ ∃ words, Render g words ws := by
  rw [reference r.1,transferList,choice,reference r.2,empty_iff,nonempty_series]
  constructor
  · rintro (h | ⟨w,rest⟩)
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    · exact ⟨w,.inr rest⟩
  · rintro ⟨_,⟨h,rfl⟩ | h⟩
    · exact .inl h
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
      rcases h with dash | ⟨ne,each⟩
      · exact ⟨_,.inl ⟨dash,rfl⟩⟩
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

