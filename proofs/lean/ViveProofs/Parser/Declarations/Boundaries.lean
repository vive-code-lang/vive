-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Endings
import ViveProofs.Grammar.Lexer.Heads
import ViveProofs.Parser.Declarations.Sentinel
import ViveProofs.Parser.Declarations.Items

/-! Declaration boundaries detected by the production head scan.
    The grammatical depth and final marker have the same effect on
    the original array as on the consumed segment. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor)
open Grammar (Rules Rule)
open Grammar.Delimiters (balanced effect step walk ends mark last)
open Grammar.Lexer (depthAt boundary keywordAt PhysicalProc)

def stops (g : Rules) (name : String) := ends g g.length (.ref name) true

structure BoundaryRules (g : Rules) : Prop where
  braces : balanced g
  imports : stops g "import-decl"
  items : stops g "declaration"

def boundaryRules (g : Rules) : Except String (PLift (BoundaryRules g)) := do
  if h : balanced g then
    if imports : stops g "import-decl" then
      if items : stops g "declaration" then return ⟨h,imports,items⟩
      throw "expected a final delimiter in each declaration"
    throw "expected a final delimiter in each import"
  throw "unbalanced braces in grammar production"

private def lastAt (ts : Array Token) : Nat → Bool
  | 0 => false
  | i+1 => mark (Grammar.Lexer.spelling ts i)

private theorem boundary_eq : boundary ts i = (depthAt ts i == 0 && lastAt ts i) := by
  cases i <;> rfl

private theorem track (seg : Segment ts i xs j) (limit : j ≤ ts.size) :
    walk xs (depthAt ts i) = depthAt ts j ∧ last xs (lastAt ts i) = lastAt ts j := by
  induction seg with
  | nil => exact ⟨rfl,rfl⟩
  | @next i xs j tail ih =>
    have size := tail.length
    have inside : i < ts.size := by omega
    simpa [walk,last,depthAt,lastAt,step,Grammar.Lexer.spelling,inside] using ih limit

structure Ready (s : Cursor) : Prop where
  inside : s.pos < s.tokens.size
  boundary : boundary s.tokens s.pos

theorem Ready.depth (h : Ready s) : depthAt s.tokens s.pos = 0 := by
  have := h.boundary
  rw [boundary_eq,Bool.and_eq_true,beq_iff_eq] at this
  exact this.1

theorem ready_of (h : Syntax g r s t) (braces : balanced g) (closing : ends g n r true)
    (neutral : effect 0 r = some 0) (safe : excludesSentinel g) (ok : skips r)
    (marked : Terminated s.tokens) (inside : s.pos < s.tokens.size) (zero : depthAt s.tokens s.pos = 0) :
    Ready t := by
  have live := syntax_bound h safe ok marked inside
  obtain ⟨same,xs,seg,derives⟩ := h
  obtain ⟨dp,ed⟩ := track seg (Nat.le_of_lt live)
  refine ⟨by rwa [same],?_⟩
  rw [same,boundary_eq,Bool.and_eq_true,beq_iff_eq,←dp,←ed,zero]
  exact ⟨Grammar.Delimiters.walk_effect braces derives neutral 0,
    Grammar.Delimiters.last_mark derives closing (.inl rfl)⟩

theorem Ready.after (h : Ready s) (form : Syntax g (.ref name) s t) (braces : balanced g)
    (closing : stops g name) (safe : excludesSentinel g) (marked : Terminated s.tokens) : Ready t :=
  ready_of form braces closing rfl safe rfl marked h.inside h.depth

private theorem spelling_at (h : s.pos + i < s.tokens.size) : Grammar.Lexer.spelling s.tokens (s.pos+i) = (token s i).text := by
  simp [Grammar.Lexer.spelling,token,h]

private theorem step_live (marked : Terminated s.tokens) (inside : s.pos < s.tokens.size)
    (word : (token s).text ≠ "<eof>") : s.pos+1 < s.tokens.size := by
  by_cases more : s.pos+1 < s.tokens.size
  · exact more
  have end_ := (marked.index (Array.getElem?_eq_getElem inside)).mpr (by omega)
  simp [token,inside,end_] at word

private theorem positions (v : Visibility s pub u) (inside : s.pos < s.tokens.size) (marked : Terminated s.tokens) :
    keywordAt s.tokens s.pos = u.pos ∧ u.pos < u.tokens.size := by
  have word : Grammar.Lexer.spelling s.tokens s.pos = (token s).text := spelling_at (i := 0) inside
  cases v with
  | private_ no => simp [keywordAt,word,no,inside]
  | public_ yes =>
    refine ⟨by simp [keywordAt,word,yes,advance],?_⟩
    exact step_live marked inside (by simp [yes])

theorem Ready.proc (h : Ready s) (marked : Terminated s.tokens) (v : Visibility s pub u)
    (proc : IsFrame u) : Grammar.Lexer.Fallback s.tokens false := by
  obtain ⟨idx,live⟩ := positions v h.inside marked
  obtain ⟨kw,next⟩ := proc
  have forward := v.span.forward
  have same := v.span.tokens
  have after := step_live (same.symm ▸ marked) live (by simp [kw])
  refine ⟨s.pos,by rw [← same]; omega,h.boundary,?_⟩
  change PhysicalProc s.tokens s.pos
  unfold PhysicalProc
  rw [idx,←same]
  exact ⟨(spelling_at (i := 0) live).trans kw,by rwa [spelling_at after]⟩

end ViveProofs.Parser.Declarations
