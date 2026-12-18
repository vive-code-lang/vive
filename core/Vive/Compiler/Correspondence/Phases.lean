-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Segments

/-! Validate the boundaries of a sequence of source evaluations.
    A direct successor cannot skip an observation. Other edges into
    the interval must preserve all intervening boundaries. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

structure Phase where
  first : Nat
  ready : Nat

/-- Carry every previous end, even when a malformed stage ends
    before it starts. Publication is a stage of zero duration. -/
@[specialize] private def follows (phase : α → Phase) (lo : Nat) : List α → Bool
  | [] => true
  | x :: xs =>
    let p := phase x
    lo ≤ p.first && follows phase (max lo p.ready) xs

private theorem follows_iff (phase : α → Phase) (lo : Nat) (xs : List α) :
    follows phase lo xs ↔ (∀ x ∈ xs, lo ≤ (phase x).first) ∧
      xs.Pairwise (fun a b => (phase a).ready ≤ (phase b).first) := by
  induction xs generalizing lo with
  | nil => simp [follows]
  | cons x xs ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq,ih,List.forall_mem_cons,List.pairwise_cons,
      Nat.max_le,forall_and,and_assoc]

@[inline] def decideOrder (xs : List α) (phase : α → Phase) :
    Decidable (xs.Pairwise (fun a b => (phase a).ready ≤ (phase b).first)) :=
  decidable_of_iff (follows phase 0 xs) (by simp [follows_iff])

structure Phases where
  list : List Phase
  stop : Nat

namespace Phases
variable {xs : Phases} {p : Program} {q : CheckedProc} {i j k : Nat}

def start (xs : Phases) := (xs.list.head?.map (·.first)).getD xs.stop

abbrev Ordered (xs : Phases) :=
  xs.start ≤ xs.stop ∧ (∀ x ∈ xs.list, xs.start ≤ x.first ∧ x.first ≤ x.ready ∧ x.ready ≤ xs.stop) ∧
    xs.list.Pairwise (fun x y => x.ready ≤ y.first)

instance (xs : Phases) : Decidable xs.Ordered := by
  letI : Decidable (xs.list.Pairwise (fun a b => a.ready ≤ b.first)) := decideOrder xs.list id
  unfold Ordered
  infer_instance

abbrev Keeps (xs : Phases) (i j : Nat) :=
  xs.start < j → j ≤ xs.stop → xs.start ≤ i ∧ i < j ∧
    (j ≤ i+1 ∨ ∀ x ∈ xs.list, (x.first < j → x.first ≤ i) ∧ (x.ready < j → x.ready ≤ i))

instance : Decidable (xs.Keeps i j) := by
  if outsideOrNext : xs.stop < j ∨ j = i + 1 then exact .isTrue (by intro lo hi; omega)
  else unfold Keeps; infer_instance

def covers (xs : Phases) (i : Nat) : Instr → Prop
  | .jump j => xs.Keeps i j
  | .step _ y n => xs.Keeps i y ∧ xs.Keeps i n
  | _ => True

instance : Decidable (xs.covers i ins) := by cases ins <;> unfold covers <;> infer_instance

abbrev Safe (xs : Phases) (p : Program) :=
  Certification.Every p.schedule.code xs.covers

abbrev Valid (xs : Phases) (p : Program) := xs.Ordered ∧ (xs.start = xs.stop ∨ xs.Safe p)

private theorem Keeps.progress (ok : xs.Keeps i j) : Progress xs.start xs.stop i j :=
  fun a b => ⟨(ok a b).1,(ok a b).2.1⟩

private theorem Valid.covers (ok : Valid xs p) (hit : p.read i = some ins) : xs.covers i ins := by
  rcases ok.2 with same|safe
  · have jump j : xs.Keeps i j := by intro a b; omega
    cases ins <;> first | exact jump _ | exact ⟨jump _,jump _⟩ | trivial
  · exact safe hit

theorem Valid.increasing (ok : Valid xs p) : Increasing p xs.start xs.stop := by
  intro i ins hit
  have covered := ok.covers hit
  cases ins
  case jump => exact Keeps.progress covered
  case step => exact ⟨covered.1.progress,covered.2.progress⟩
  all_goals trivial

abbrev Marker (xs : Phases) (k : Nat) := ∃ x ∈ xs.list, k = x.first ∨ k = x.ready

theorem Marker.first (used : x ∈ xs.list) : xs.Marker x.first := ⟨x,used,Or.inl rfl⟩
theorem Marker.ready (used : x ∈ xs.list) : xs.Marker x.ready := ⟨x,used,Or.inr rfl⟩

theorem Ordered.within (ok : xs.Ordered) (used : xs.Marker k) : Within xs.start xs.stop k := by
  obtain ⟨x,mem,h⟩ := used
  obtain ⟨a,b,c⟩ := ok.2.1 _ mem
  rcases h with rfl|rfl <;> constructor <;> omega

def mark (xs : Phases) (i : Nat) : Checkpoint := ⟨i,xs.stop,fun _ _ => .ok (.word 0)⟩

theorem Valid.test (ok : xs.Valid p) (marked : xs.Marker k) : Test p q policy width (xs.mark k) := by
  have lo := (ok.1.within marked).1
  have next {a b : Nat} (edge : xs.Keeps a b) (left : k < b) (right : b ≤ xs.stop) : k ≤ a ∧ a ≤ xs.stop := by
    obtain ⟨_,lt,direct|used⟩ := edge (by omega) right
    · omega
    · obtain ⟨x,mem,h⟩ := marked
      have bounds := used x mem
      rcases h with rfl|rfl
      · exact ⟨bounds.1 left,by omega⟩
      · exact ⟨bounds.2 left,by omega⟩
  intro a b s t _ edge low high
  change k < b at low
  change b ≤ xs.stop at high
  refine ⟨?_,rfl⟩
  cases edge with
  | jump hit => exact next (ok.covers hit) low high
  | act hit _ =>
    exact next (by split <;> first | exact (ok.covers hit).1 | exact (ok.covers hit).2) low high
  | insert => exact ⟨Nat.le_of_lt low,high⟩

structure Samples (xs : Phases) (p : Program) (q : CheckedProc) (policy : RunPolicy)
    (initial out : Slots) (events : List Event) (get : Nat → Visit) : Prop where
  ordered : xs.Ordered
  once : ∃ trail, Segment p q policy initial xs.start xs.stop out events trail ∧
    ∀ k, xs.Marker k → (k,get k) ∈ (xs.stop,Visit.mk out events) :: trail
  at_ : ∀ k, xs.Marker k →
    Projected p q policy initial k (get k).slots (get k).events ∧ (get k).events <+: events
  before : ∀ i j, xs.Marker i → xs.Marker j → i ≤ j → (get i).events <+: (get j).events

theorem Valid.samples (proof : xs.Valid p)
    (run : Projected p q policy initial xs.stop out events) :
    ∃ get, Points (Test p q policy initial.size) (Projected p q policy initial) xs.stop ⟨out,events⟩ get ∧
      xs.Samples p q policy initial out events get := by
  obtain ⟨trail,path⟩ := proof.increasing.segment run ⟨proof.1.1,Nat.le_refl _⟩
  obtain ⟨get,obs⟩ := path.recording
  have live (i) (h : xs.Marker i) : (xs.mark i).live xs.stop := ⟨(proof.1.within h).2,Nat.le_refl _⟩
  refine ⟨get,obs.lookup,proof.1,⟨trail,path,?_⟩,?_,?_⟩
  · intro k mark_
    exact obs.member _ (proof.test mark_) (proof.1.within mark_).1 (live _ mark_)
  · intro k mark_
    obtain ⟨at_,pref,_⟩ := obs.lookup.at_ _ (proof.test mark_) (live _ mark_)
    exact ⟨at_,pref⟩
  · intro i j left right h
    exact obs.lookup.ordered _ _ (proof.test left) (proof.test right) (live _ left) (live _ right) h

theorem Samples.current {get : Nat → Visit} (path : xs.Samples p q policy initial out events get)
    (marked : xs.Marker xs.stop) : get xs.stop = ⟨out,events⟩ := by
  obtain ⟨trail,seg,once⟩ := path.once
  rcases List.mem_cons.mp (once _ marked) with h|h
  · exact (Prod.mk.inj h).2
  · exact ((List.nodup_cons.mp seg.once).1 (List.mem_map_of_mem (f:=Prod.fst) h)).elim

theorem Samples.counts {get : Nat → Visit} (path : xs.Samples p q policy initial out events get) :
    ∃ trail, Segment p q policy initial xs.start xs.stop out events trail ∧
      ∀ k, xs.Marker k → (xs.stop :: trail.map Prod.fst).count k = 1 := by
  obtain ⟨trail,seg,member⟩ := path.once
  exact ⟨trail,seg,fun k mark_ => seg.count (member k mark_)⟩

/-- In an unfinished evaluation the markers already reached occur
    once. All later markers are still absent from this segment. -/
theorem Valid.visited (v : xs.Valid p) (run : Projected p q policy initial i s log)
    (inRange : Within xs.start xs.stop i) :
    ∃ trail, Segment p q policy initial xs.start i s log trail ∧
      ∀ k, xs.Marker k → (i :: trail.map Prod.fst).count k = if k ≤ i then 1 else 0 := by
  obtain ⟨trail,path⟩ := v.increasing.segment run inRange
  obtain ⟨get,seen⟩ := path.recording
  refine ⟨trail,path,?_⟩
  intro k used
  split
  · rename_i le
    have past := seen.member _ (v.test used) (v.1.within used).1 ⟨le,inRange.2⟩
    exact path.count past
  · rename_i pending
    apply List.count_eq_zero_of_not_mem
    intro mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact pending (Nat.le_refl _)
    · exact pending (Nat.le_of_lt ((List.pairwise_cons.mp path.order).1 _ h))

end Phases
end Vive.Compiler.Correspondence.Frame.Order
