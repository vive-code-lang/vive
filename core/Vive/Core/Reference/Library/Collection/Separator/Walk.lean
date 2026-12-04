-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Separator.Model

/-! The caller may judge a resident using its original
    absolute index and value. Every successful probe
    reduces the remaining search or finds the delimiter. -/
namespace Vive.Core.Reference.Library.Collection

namespace Separator

abbrev Predicate := Nat→Value→UInt64
def mark (f : Predicate) (s : Slice) (i : Nat) := f i (s.element i) != 0
def clean (f : Nat→Bool) (a b : Nat) := ∀ i,a≤i → i<b → f i=false
namespace Scan
variable (s : Scan)
def reply (f : Predicate) (h : s.live) : Reply :=
  let p := s.probe h
  ⟨p,f p.index p.item⟩
def step (f : Predicate) (h : s.live) := (s.probe h).next (mark f s.bounds.source s.pending)
def rem := if s.back then s.pos-s.bounds.low else s.bounds.high-s.pos
def measure := if s.hit then 0 else s.rem
theorem enabled (h : s.live) : s.hit=false ∧ ¬s.bounds.last ∧ s.pos≠s.bounds.bound s.back := by
  exact ⟨Bool.eq_false_iff.mpr (fun e=>h (.inl e)),fun e=>h (.inr (.inl e)),fun e=>h (.inr (.inr e))⟩
theorem progress (h : s.live) : 0<s.rem := by
  have eq := (s.enabled h).2.2; have v := s.valid
  unfold Bounds.bound at eq; unfold rem
  cases b : s.back <;> simp [b] at * <;> omega
theorem smaller (f : Predicate) (h : s.live) : (s.step f h).measure<s.measure := by
  have nz := s.progress h; have previous := (s.enabled h).1
  change (if mark f s.bounds.source s.pending then 0 else (s.step f h).rem)<(if s.hit then 0 else s.rem)
  rw [previous]; by_cases yes : mark f s.bounds.source s.pending
  · simp [yes,nz]
  · simp only [yes,Bool.false_eq_true,↓reduceIte]
    have pos : (s.step f h).pos=if s.back then s.pos-1 else s.pos+1 := by
      simp only [step,Probe.next,probe,yes,Bool.false_or]; cases b : s.back <;> simp [pending,b]
    change (if s.back then (s.step f h).pos-s.bounds.low else s.bounds.high-(s.step f h).pos)<s.rem
    rw [pos];cases b : s.back <;> simp [rem,b] at * <;> omega
def run (s : Scan) (f : Predicate) : Scan := if h : s.live then (s.step f h).run f else s
termination_by s.measure
decreasing_by apply smaller
theorem end_ (s : Scan) (f) : (s.run f).stopped ∧ (s.run f).bounds=s.bounds ∧ (s.run f).back=s.back := by
  rw [run]; split
  · rename_i h;exact end_ (s.step f h) f
  · rename_i h;exact ⟨Decidable.byContradiction h,rfl,rfl⟩
termination_by s.measure
decreasing_by apply smaller
def prior (i) := if s.back then s.pos+flag s.hit≤i ∧ i<s.bounds.high else s.bounds.low≤i ∧ i<s.pos
structure Examined (s : Scan) (f : Predicate) : Prop where
  hit : s.hit → mark f s.bounds.source s.pos
  allowed : s.hit → ¬s.bounds.last
  before : ∀ i,s.prior i → mark f s.bounds.source i=false
theorem init (b : Bounds) (other h) (f) : Examined (start b other h) f := by
  refine ⟨fun h=>by contradiction,fun h=>by contradiction,fun i h=>?_⟩
  simp [prior,start,Bounds.point,flag,Boundary.flag] at h
  split at h <;> omega
theorem advanced (h : s.live) (previous : Examined s f) : Examined (s.step f h) f := by
  let yes := mark f s.bounds.source s.pending
  have position : (s.step f h).pos=if yes || s.back then s.pending else s.pending+1 := rfl
  have hit : (s.step f h).hit=yes := rfl
  have v : s.bounds.inside s.pending := (s.probe h).valid
  have before := (s.enabled h).1
  refine ⟨?_,fun _=>(s.enabled h).2.1,?_⟩
  · intro ok; rw [hit] at ok; rw [position];simp only [ok,Bool.true_or,↓reduceIte];exact ok
  · intro i p
    have h' : s.prior i ∨ (i=s.pending ∧ yes=false) := by
      have nz := s.progress h
      unfold prior at *
      change (if s.back then (s.step f h).pos+flag (s.step f h).hit≤i ∧ i<s.bounds.high else
        s.bounds.low≤i ∧ i<(s.step f h).pos) at p
      rw [position,hit] at p
      rw [before]
      cases d : s.back <;> cases y : yes <;>
        simp [d,y,flag,Boundary.flag,rem,pending] at p nz ⊢ <;> omega
    rcases h' with e|⟨rfl,e⟩
    · exact previous.before i e
    · exact e
theorem examined (s : Scan) (f : Predicate) (phase : Examined s f) : Examined (s.run f) f := by
  rw [run];split
  · rename_i h; exact examined (s.step f h) f (s.advanced h phase)
  · exact phase
termination_by s.measure
decreasing_by apply smaller
theorem clear (stop : s.stopped) (exam : Examined s f) (v : ¬s.bounds.last) :
    clean (mark f s.bounds.source) s.piece.low s.piece.high := by
  intro i l h;apply exam.before
  rcases stop with found|done|pos
  · cases d : s.back <;> simp [piece,Bounds.piece,prior,found,d,flag,Boundary.flag] at * <;> omega
  · contradiction
  · cases d : s.back <;> cases hit : s.hit <;> simp [Bounds.bound,piece,Bounds.piece,prior,d,hit,flag,Boundary.flag] at * <;> omega
end Scan
end Separator

end Vive.Core.Reference.Library.Collection
