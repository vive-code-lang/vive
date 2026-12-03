-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Chart.Input

/-! A span stores the end position, its tree, and a difference list
of consumed tokens. Concatenation needs no traversal of either tree. -/
namespace ViveProofs.Grammar.Chart

structure Segment (c : Input α) (i : Pos c) where
  stop : Pos c
  prepend : List α → List α
  append : ∀ ys, prepend ys = prepend [] ++ ys
  route : Path c.steps i.val (prepend []) stop.val

structure Span (c : Input α) (r : Rule) (i : Pos c) extends Segment c i where
  tree : Tree
  reads : ∀ ys, consume c.rules c.vocab tree r (prepend ys) = some ys

abbrev At {c : Input α} (k : Site c) : Type := Span c k.term k.pos

variable {α : Type} {c : Input α} {i : Pos c}

def Span.output (s : Span c r i) := (s.tree, s.prepend [])

theorem Span.checked (s : Span c r i) : check c.rules c.vocab r (s.prepend []) s.tree := by
  simp [check,s.reads]

def HasEnd (xs : List (Span c r i)) (n : Nat) := ∃ x ∈ xs, x.stop.val = n

private def leaf (edge : (j,x) ∈ c.steps[i.val]?.getD [])
    (ok : ∀ ys, consume c.rules c.vocab .leaf r (x::ys) = some ys) : Span c r i :=
  let path := Path.cons edge .nil
  ⟨⟨⟨j,path.position i.property⟩, List.cons x, fun _ => rfl, path⟩, .leaf, ok⟩

private def terminals (c : Input α) (r : Rule) (i : Pos c) (test : α → Bool)
    (ok : ∀ x, test x → ∀ ys, consume c.rules c.vocab .leaf r (x::ys) = some ys) :=
  (c.steps[i.val]?.getD []).attach.filterMap fun e =>
    if hit : test e.val.2 then some (leaf e.property (ok _ hit)) else none

private theorem terminals_hit (path : Path c.steps i.val [x] j) (h : test x = true) :
    HasEnd (terminals c r i test ok) j := by
  let v := leaf path.one (ok x h)
  exact ⟨v, List.mem_filterMap.mpr ⟨⟨(j,x), path.one⟩, List.mem_attach .., by simp [h, v]⟩, rfl⟩

def literal (i : Pos c) (text : String) :=
  terminals c (.literal text) i (c.vocab.literal text) fun _ h _ => by simp [consume,h]

def token (i : Pos c) (kind : String) :=
  terminals c (.token kind) i (c.vocab.token kind) fun _ h _ => by simp [consume,h]

theorem literal_hit (path : Path c.steps i.val [x] j) (h : c.vocab.literal text x) :
    HasEnd (literal i text) j := terminals_hit path h

theorem token_hit (path : Path c.steps i.val [x] j) (h : c.vocab.token kind x) :
    HasEnd (token i kind) j := terminals_hit path h

private def Segment.empty (c : Input α) (i : Pos c) : Segment c i := ⟨i,id,fun _ => rfl,.nil⟩

private def Segment.join (x : Segment c i) (y : Segment c x.stop) : Segment c i where
  stop := y.stop
  prepend := x.prepend ∘ y.prepend
  append xs := by
    simp only [Function.comp_apply]
    rw [x.append (y.prepend xs), y.append xs, x.append (y.prepend []), List.append_assoc]
  route := by
    simp only [Function.comp_apply]
    rw [x.append (y.prepend [])]
    exact x.route.append y.route

namespace Span

def absent (i : Pos c) : Span c (.optional a) i := ⟨Segment.empty c i, .empty, fun _ => rfl⟩
def nil (i : Pos c) : Span c (.many a) i := ⟨Segment.empty c i, .empty, fun _ => rfl⟩
def present (x : Span c a i) : Span c (.optional a) i := ⟨x.toSegment, .some x.tree, x.reads⟩
def left (x : Span c a i) : Span c (.alt a b) i := ⟨x.toSegment, .left x.tree, x.reads⟩
def right (x : Span c b i) : Span c (.alt a b) i := ⟨x.toSegment, .right x.tree, x.reads⟩

def ref (h : c.rules.lookup n = some r) (x : Span c r i) : Span c (.ref n) i :=
  ⟨x.toSegment, .ref x.tree, by simpa [consume,h] using x.reads⟩

def seq (x : Span c a i) (y : Span c b x.stop) : Span c (.seq a b) i :=
  ⟨x.toSegment.join y.toSegment, .seq x.tree y.tree, fun ys => by
    simp only [consume,Segment.join,Function.comp_apply,x.reads,Option.bind,y.reads]⟩

def more (x : Span c a i) (y : Span c (.many a) x.stop) : Span c (.many a) i :=
  ⟨x.toSegment.join y.toSegment, .more x.tree y.tree, fun ys => by
    simp only [consume,Segment.join,Function.comp_apply,x.reads,Option.bind,y.reads]⟩

end Span
end ViveProofs.Grammar.Chart
