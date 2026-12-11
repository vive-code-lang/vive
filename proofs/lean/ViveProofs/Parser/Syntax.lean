-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Region
import ViveProofs.Grammar.Lexical
import ViveProofs.Grammar.Shapes

/-! Grammar judgments over the portion of the located stream consumed
    between two parser cursors. Metadata collected during a read can
    change, but the array of tokens stays fixed. -/
namespace ViveProofs.Parser

open Vive.Surface (Token Cursor validName)
open Grammar (Rule Rules Derives)
open Grammar.Lexical (vocabulary)

/-- In a value declaration, names already in scope have ordinary
    identifier spellings. The initial value cursor has an empty scope. -/
def PlainNames (s : Cursor) : Prop := ∀ n, Named s n → validName n

theorem PlainNames.span (h : PlainNames s) (step : Span s t) : PlainNames t := by
  intro n named
  exact h n (by rwa [Named,step.names] at named)

theorem PlainNames.advance (h : PlainNames s) : PlainNames (advance s) := h.span .advance

/-- The consecutive tokens seen by the actual cursor. -/
inductive Segment (ts : Array Token) : Nat → List Token → Nat → Prop
  | nil : Segment ts i [] i
  | next : Segment ts (i+1) xs j → Segment ts i (ts[i]?.getD ts.back! :: xs) j

theorem Segment.append (a : Segment ts i xs j) (b : Segment ts j ys k) :
    Segment ts i (xs ++ ys) k := by
  induction a with
  | nil => exact b
  | next _ ih => exact .next (ih b)

theorem Segment.length (a : Segment ts i xs j) : i + xs.length = j := by
  induction a with
  | nil => rfl
  | next _ ih => simp; omega

theorem Segment.slice (a : Segment ts i xs j) (stop : j ≤ ts.size) :
    xs = (ts.toList.drop i).take (j-i) := by
  induction a with
  | nil => simp
  | @next i xs j tail ih =>
    have len := tail.length
    have atPos : i < ts.size := by omega
    rw [List.drop_eq_getElem_cons (show i < ts.toList.length by simpa), show j-i = (j-(i+1))+1 by omega]
    simp [atPos, ih stop]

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

theorem Segment.array (order : i ≤ j) (limit : j ≤ ts.size) :
    Segment ts i (ts.extract i j).toList j := by
  rw [Array.toList_extract]
  exact Segment.extract ts i j order limit

/-- The grammar production accounts for the entire segment read between
    the two cursors, including source positions on all its tokens. -/
def Syntax (g : Rules) (r : Rule) (s t : Cursor) : Prop :=
  t.tokens = s.tokens ∧ ∃ xs, Segment s.tokens s.pos xs t.pos ∧ Derives g vocabulary r xs

namespace Syntax

theorem literal (spelling : (token s).text = w) : Syntax g (.literal w) s (advance s) :=
  ⟨rfl,_,.next .nil,.literal (beq_iff_eq.mpr spelling)⟩

theorem lexical (valid : vocabulary.token k (token s)) : Syntax g (.token k) s (advance s) :=
  ⟨rfl,_,.next .nil,.token valid⟩

theorem ident (valid : validName (token s).text) : Syntax g (.token "IDENT") s (advance s) := lexical valid

theorem focus (a : Syntax g r s t) (start : s'.tokens = s.tokens) (pos : s'.pos = s.pos)
    (finish : t'.tokens = t.tokens) (next : t'.pos = t.pos) : Syntax g r s' t' := by
  simpa only [Syntax,start,pos,finish,next] using a

theorem map (a : Syntax g r s t)
    (include_ : ∀ xs, Derives g vocabulary r xs → Derives g vocabulary b xs) : Syntax g b s t := by
  obtain ⟨eq,_,seg,d⟩ := a
  exact ⟨eq,_,seg,include_ _ d⟩

theorem grant (a : Syntax g r s t) (ok : Grammar.Grants g name r) : Syntax g (.ref name) s t :=
  a.map fun _ d => ok _ d

theorem seq (left : Syntax g a s t) (right : Syntax g b t u) : Syntax g (.seq a b) s u := by
  obtain ⟨eq,xs,p,h⟩ := left
  obtain ⟨same,ys,q,k⟩ := right
  exact ⟨same.trans eq,_,p.append (eq ▸ q),.seq h k⟩

theorem left (h : Syntax g a s t) : Syntax g (.alt a b) s t := h.map fun _ => .left
theorem right (h : Syntax g b s t) : Syntax g (.alt a b) s t := h.map fun _ => .right

theorem absent : Syntax g (.optional a) s s := ⟨rfl, [], .nil, .absent⟩
theorem present (h : Syntax g a s t) : Syntax g (.optional a) s t := h.map fun _ => .present

theorem none : Syntax g (.many a) s s := ⟨rfl, [], .nil, .nil⟩
theorem more (first : Syntax g a s t) (rest : Syntax g (.many a) t u) : Syntax g (.many a) s u :=
  (first.seq rest).map fun _ d => by cases d; exact .more (by assumption) (by assumption)

theorem single (first : Syntax g a s t) : Syntax g (.many a) s t := first.more none

theorem slice (h : Syntax g r s t) (stop : t.pos ≤ s.tokens.size) :
    Derives g vocabulary r ((s.tokens.toList.drop s.pos).take (t.pos-s.pos)) := by
  obtain ⟨_,_,p,d⟩ := h
  rwa [p.slice stop] at d

end Syntax

/-- A judgment over the consumed segment of each read. Plain names are
    stable within that segment because a read preserves the scope. -/
def Yields (p : ReadRule α) (shape : Cursor → Cursor → Prop) :=
  ∀ {s x t}, PlainNames s → p s x t → Span s t ∧ shape s t

def Produces (g : Rules) (r : Rule) (p : ReadRule α) := Yields p (Syntax g r)

end ViveProofs.Parser
