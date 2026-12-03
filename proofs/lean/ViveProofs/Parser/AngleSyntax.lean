-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Syntax
import ViveProofs.Grammar.Angles.Projection

/-! Compose a located EBNF derivation across type-argument boundaries.
    A split right shift carries the original token into the marked
    grammar as two adjacent angle closers. The segment always records
    the original source array. -/
namespace ViveProofs.Grammar.Angles

theorem Expansion.append (a : Expansion xs ms) (b : Expansion ys ns) : Expansion (xs ++ ys) (ms ++ ns) := by
  induction a with
  | nil => exact b
  | keep _ ih => exact .keep ih
  | split eq _ ih => exact .split eq ih

structure Grants (g : Rules) (name : String) (shape : Rule) : Prop where
  source : Grammar.Grants g name shape
  marked : Grammar.Grants (rules g) name shape

structure Supplies (g needs : Rules) : Prop where
  source : Grammar.Supplies g needs
  marked : Grammar.Supplies (rules g) needs

def supply (g needs : Rules) : Except String (PLift (Supplies g needs)) := do
  let source ← Grammar.supply g needs
  let marked ← Grammar.supply (rules g) needs
  return ⟨⟨source.down,marked.down⟩⟩

theorem Supplies.get (h : Supplies g needs) (name shape) (mem : (name,shape) ∈ needs) : Grants g name shape :=
  ⟨h.source name shape mem,h.marked name shape mem⟩

end ViveProofs.Grammar.Angles

namespace ViveProofs.Parser
open Grammar (Rule Rules)
open Grammar.Lexical (vocabulary)
open Vive.Surface (Cursor Token)

theorem Segment.extract (ts : Array Token) (lo hi : Nat) (order : lo ≤ hi) (bound : hi ≤ ts.size) :
    Segment ts lo ((ts.toList.drop lo).take (hi-lo)) hi := by
  by_cases same : lo = hi
  · subst hi
    simpa using (Segment.nil (i := lo) (ts := ts))
  have here : lo < ts.size := by omega
  rw [List.drop_eq_getElem_cons (show lo < ts.toList.length by simpa),show hi-lo = (hi-(lo+1))+1 by omega]
  have next := extract ts (lo+1) hi (by omega) bound
  simpa [here] using Segment.next next
termination_by hi-lo

def AngleSyntax (g : Rules) (r : Rule) (s t : Cursor) :=
  t.tokens = s.tokens ∧ ∃ xs, Segment s.tokens s.pos xs t.pos ∧ Grammar.Angles.Derives g vocabulary r xs

namespace AngleSyntax
open Grammar.Angles (Mark)

/-- Embed a source derivation that used each shift token whole. -/
theorem original (closed : Grammar.Closed g) (h : Syntax g (.ref name) s t) : AngleSyntax g (.ref name) s t := by
  obtain ⟨eq,xs,seg,tree⟩ := h
  exact ⟨eq,xs,seg,Grammar.Angles.Derives.original closed tree⟩

theorem literal (text : (token s).text = w) : AngleSyntax g (.literal w) s (advance s) :=
  ⟨rfl,_,.next .nil,_,.keep .nil,.literal (beq_iff_eq.mpr text),.literal (beq_iff_eq.mpr text)⟩

theorem lexical (valid : vocabulary.token k (token s)) : AngleSyntax g (.token k) s (advance s) := by
  have used : k ≠ "" := by rintro rfl; cases valid
  have head : (Grammar.Angles.vocabulary vocabulary).token k (.raw (token s)) := by
    simpa [Grammar.Angles.vocabulary,used] using valid
  exact ⟨rfl,_,.next .nil,_,.keep .nil,.token head,.token valid⟩

theorem focus (a : AngleSyntax g r s t) (start : s'.tokens = s.tokens) (pos : s'.pos = s.pos)
    (finish : t'.tokens = t.tokens) (next : t'.pos = t.pos) : AngleSyntax g r s' t' := by
  simpa only [AngleSyntax,start,pos,finish,next] using a

theorem grant (a : AngleSyntax g r s t) (ok : Grammar.Angles.Grants g name r) : AngleSyntax g (.ref name) s t := by
  obtain ⟨eq,xs,seg,marks,split,marked,tree⟩ := a
  exact ⟨eq,xs,seg,marks,split,ok.marked _ marked,ok.source _ tree⟩

private theorem map (h : AngleSyntax g a s t)
    (f : ∀ {α} {g} {v : Grammar.Vocabulary α} {xs}, Grammar.Derives g v a xs → Grammar.Derives g v b xs) :
    AngleSyntax g b s t := by
  obtain ⟨eq,xs,seg,marks,split,marked,tree⟩ := h
  exact ⟨eq,xs,seg,marks,split,f marked,f tree⟩

private theorem combine (a : AngleSyntax g p s t) (b : AngleSyntax g q t u)
    (f : ∀ {α} {g} {v : Grammar.Vocabulary α} {xs ys},
      Grammar.Derives g v p xs → Grammar.Derives g v q ys → Grammar.Derives g v r (xs ++ ys)) :
    AngleSyntax g r s u := by
  obtain ⟨eq,xs,seg,marks,split,marked,tree⟩ := a
  obtain ⟨same,ys,tail,more,cut,seen,body⟩ := b
  refine ⟨same.trans eq,_,seg.append (eq ▸ tail),_,split.append cut,f marked seen,?_⟩
  rw [List.map_append]
  exact f tree body

theorem seq (left : AngleSyntax g a s t) (right : AngleSyntax g b t u) : AngleSyntax g (.seq a b) s u :=
  left.combine right Grammar.Derives.seq

theorem left (h : AngleSyntax g a s t) : AngleSyntax g (.alt a b) s t := h.map Grammar.Derives.left
theorem right (h : AngleSyntax g b s t) : AngleSyntax g (.alt a b) s t := h.map Grammar.Derives.right

theorem absent : AngleSyntax g (.optional a) s s := ⟨rfl,[],.nil,[],.nil,.absent,.absent⟩
theorem present (h : AngleSyntax g a s t) : AngleSyntax g (.optional a) s t := h.map Grammar.Derives.present

theorem none : AngleSyntax g (.many a) s s := ⟨rfl,[],.nil,[],.nil,.nil,.nil⟩
theorem more (first : AngleSyntax g a s t) (rest : AngleSyntax g (.many a) t u) : AngleSyntax g (.many a) s u :=
  first.combine rest Grammar.Derives.more

theorem slice (h : AngleSyntax g r s t) (stop : t.pos ≤ s.tokens.size) :
    Grammar.Angles.Derives g vocabulary r ((s.tokens.toList.drop s.pos).take (t.pos-s.pos)) := by
  obtain ⟨_,_,seg,tree⟩ := h
  rwa [seg.slice stop] at tree

theorem of_slice (span : Span s t) (stop : t.pos ≤ s.tokens.size)
    (h : Grammar.Angles.Derives g vocabulary r ((s.tokens.toList.drop s.pos).take (t.pos-s.pos))) :
    AngleSyntax g r s t :=
  ⟨span.tokens,_,Segment.extract _ _ _ span.forward stop,h⟩

end AngleSyntax
end ViveProofs.Parser
