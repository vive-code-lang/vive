-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Backward

/-! The cursor carries a spelling of its unread interval. A
    successful selection removes exactly one letter and
    preserves the original index base and text backing. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection (Input value)
abbrev Letters := List Letter
def orient (back : Bool) (xs : Letters) := if back then xs.reverse else xs
def pick (back : Bool) (xs : Letters) := (orient back xs).head?
def rest (back : Bool) (xs : Letters) := orient back (orient back xs).tail
def attach (back : Bool) (a : Letter) (xs : Letters) := if back then xs++[a] else a::xs
theorem attach_eq (h : pick b xs=some a) : xs=attach b a (rest b xs) := by
  have e : orient b xs = a::(orient b xs).tail := by
    unfold pick at h; cases t : orient b xs <;> simp_all
  cases b
  · exact e
  · simpa [orient,attach,rest] using congrArg List.reverse e
theorem exhausted (h : pick b xs=none) : xs=[] := by
  cases b <;> simpa [pick,orient] using h

structure Span where
  lo : Nat
  hi : Nat
def Span.trim (w : Span) (b : Bool) (a : Letter) : Span :=
  if b then ⟨w.lo,a.base⟩ else ⟨a.end_,w.hi⟩
structure Selection (r : Input) (w : Span) (b : Bool) (a : Letter) (xs : Letters) : Prop where
  valid : a.valid (data r)
  lower : w.lo≤a.base
  upper : a.end_≤w.hi
  hit : if b then a.end_=w.hi else a.base=w.lo
  remaining : Spells (data r) (w.trim b a).lo (w.trim b a).hi xs
theorem choose {r : Input} {w : Span} (h : Spells (data r) w.lo w.hi (attach b a xs)) : Selection r w b a xs := by
  cases b
  · obtain ⟨e,v,more⟩ := h.head
    exact ⟨v,Nat.le_of_eq e.symm,more.le,e,more⟩
  · obtain ⟨more,v,e⟩ := h.last
    exact ⟨v,more.le,Nat.le_of_eq e,e,more⟩
structure Cursor where
  text : Input
  base : Nat
  window : Span
  letters : Letters
  bound : total text<2^64
  low : base≤window.lo
  high : window.hi≤total text
  spelling : Spells (data text) window.lo window.hi letters

namespace Cursor
variable (s : Cursor)
abbrev lo := s.window.lo
abbrev hi := s.window.hi
abbrev item (b) := pick b s.letters
abbrev tail (b) := rest b s.letters
theorem chosen (hit : s.item b=some a) : Selection s.text s.window b a (s.tail b) := by
  apply choose
  have t := s.spelling
  rw [attach_eq hit] at t
  exact t
theorem idle (miss : s.item b=none) : s.lo=s.hi := by
  have h := s.spelling
  rw [exhausted miss] at h
  exact h.nil
theorem live (hit : s.item b=some a) : s.lo<s.hi := by
  obtain ⟨v,l,h,_,_⟩ := s.chosen hit
  have := v.size
  unfold Letter.end_ at h; unfold lo hi; omega
def take (b : Bool) (a : Letter) (hit : s.item b=some a) : Cursor :=
  let c := s.chosen hit
  { s with
    window := s.window.trim b a
    letters := s.tail b
    low := by cases b <;> simp only [Span.trim,Bool.false_eq_true,↓reduceIte] <;>
      have := c.lower <;> have := s.low <;> (try unfold Letter.end_) <;> omega
    high := by cases b <;> simp only [Span.trim,Bool.false_eq_true,↓reduceIte] <;>
      have e := c.upper <;> have := s.high <;> unfold Letter.end_ at e <;> omega
    spelling := c.remaining }
def next (b : Bool) : Cursor := match h : s.item b with | none => s | some a => s.take b a h
@[simp] theorem next_text : (s.next b).text=s.text := by unfold next; split <;> rfl
@[simp] theorem next_base : (s.next b).base=s.base := by unfold next; split <;> rfl
@[simp] theorem next_letters : (s.next b).letters=s.tail b := by
  unfold next
  split
  · rename_i h
    have eq := exhausted h
    cases b <;> simp [tail,rest,orient,eq]
  · rfl
theorem moved (h : s.item b=some a) : (s.next b).window=s.window.trim b a := by
  unfold next; split <;> simp_all [take]
theorem fixed (h : s.item b=none) : s.next b=s := by unfold next; split <;> simp_all
def token := Value.record [.word s.base.toUInt64,.word s.lo.toUInt64,.word s.hi.toUInt64]
def scalar (a : Letter) := Value.record [.word a.code.toUInt64]
def index_ (a : Letter) := Value.word (a.base-s.base).toUInt64
def owner := value s.text Plan.owner
def fields (idx : Bool) (got : Option Letter) : Slots :=
  ([some s.owner,some s.token]++(if idx then [got.map s.index_] else [])++[got.map scalar]).toArray
end Cursor
def spec (idx b : Bool) (s : Cursor) : Adapter.Call :=
  let item := s.item b
  ⟨s.fields idx none,s.text.mem,s.text.policy,0,item.isSome,(s.next b).fields idx item,s.text.mem⟩
theorem full (s : Cursor) : Collection.Reachable.full (spec idx b s) := by cases idx <;> rfl

theorem start (v : Views.Fits .string r) (clean : Views.valid .string r) :
    ∃ s : Cursor, s.text=r ∧ s.base=Collection.index r Views.Plan.left ∧ s.lo=s.base ∧ s.hi=Collection.index r Views.Plan.right := by
  obtain ⟨xs,h⟩ := spelling (data r) (Collection.index r Views.Plan.left) (Views.count r) (v.clean clean)
  rw [Views.count,Nat.add_sub_of_le v.order] at h
  exact ⟨⟨r,_,⟨_,_⟩,xs,v.bound,Nat.le_refl _,v.end_,h⟩,rfl,rfl,rfl,rfl⟩

end Vive.Core.Reference.Library.UTF8.Characters
