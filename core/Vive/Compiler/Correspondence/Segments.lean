-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Checkpoints

/-! Isolate the current evaluation of an operand sequence. Within it
    lexical instructions advance strictly, while physical transfers
    can update the frame at the same lexical position. Observations
    refer to that position just before the next authored instruction. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference

abbrev Trail := List (Nat × Visit)

inductive Segment (p : Program) (q : CheckedProc) (policy : RunPolicy) (initial : Slots) (base : Nat) :
    Nat → Slots → List Event → Trail → Prop
  | begin_ (first : i = base) (past : Projected p q policy initial i s log) : Segment p q policy initial base i s log []
  | jump (prior : Segment p q policy initial base i s log seen) (hit : p.read i = some (.jump j)) (lt : i < j) :
      Segment p q policy initial base j s log ((i,⟨s,log⟩)::seen)
  | act (prior : Segment p q policy initial base i s log seen) (hit : p.read i = some (.step op y n))
      (act : Performs p.graph q.decl policy s op e ok t) (lt : i < if ok then y else n) :
      Segment p q policy initial base (if ok then y else n) t (log ++ [e]) ((i,⟨s,log⟩)::seen)
  | transfer (prior : Segment p q policy initial base i s log seen) (ok_ : emitted p q i op = true)
      (act : Performs p.graph q.decl policy s op e ok t) : Segment p q policy initial base i t (log ++ [e]) seen

variable {p : Program} {q : CheckedProc} {policy : RunPolicy} {initial s : Slots}
  {base i j stop : Nat} {seen : Trail}

theorem Segment.history (run : Segment p q policy initial base i s log seen) :
    Projected p q policy initial i s log := by
  induction run with
  | begin_ _ h => exact h
  | jump _ h _ ih => exact .jump ih h
  | act _ h act _ ih => exact .act ih h act
  | transfer _ h act ih => exact .localTransfer ih h act

private theorem after {xs : List Nat} (lt : i < j) (prior : (i::xs).Pairwise (· > ·)) :
    (j::i::xs).Pairwise (· > ·) :=
  .cons (by
    intro k mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact lt
    · exact Nat.lt_trans ((List.pairwise_cons.mp prior).1 k h) lt) prior

theorem Segment.order (run : Segment p q policy initial base i s log seen) :
    (i :: seen.map Prod.fst).Pairwise (· > ·) := by
  induction run with
  | begin_ => simp
  | jump _ _ lt ih | act _ _ _ lt ih => exact after lt ih
  | transfer _ _ _ ih => exact ih

theorem Segment.once (run : Segment p q policy initial base i s log seen) : (i :: seen.map Prod.fst).Nodup :=
  List.Pairwise.imp (fun h => Nat.ne_of_gt h) run.order

private theorem counted {k : Nat} {xs : List Nat} (distinct : xs.Nodup) (used : k ∈ xs) : xs.count k = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp distinct
    by_cases same : x = k
    · subst x
      simp [List.count_eq_zero_of_not_mem fresh]
    · have member := (List.mem_cons.mp used).resolve_left (Ne.symm same)
      simpa [List.count_cons,same] using ih uniq member

theorem Segment.count (run : Segment p q policy initial base i s log seen)
    (member : (k,v) ∈ (i,Visit.mk s log)::seen) : (i :: seen.map Prod.fst).count k = 1 :=
  counted run.once (List.mem_map_of_mem (f := Prod.fst) member)

abbrev Within (base stop i : Nat) := base ≤ i ∧ i ≤ stop
abbrev Progress (base stop i j : Nat) := base < j → j ≤ stop → base ≤ i ∧ i < j

def increases (base stop i : Nat) : Instr → Prop
  | .jump j => Progress base stop i j
  | .step _ y n => Progress base stop i y ∧ Progress base stop i n
  | _ => True

instance : Decidable (increases base stop i ins) := by cases ins <;> unfold increases <;> infer_instance

abbrev Increasing (p : Program) (base stop : Nat) :=
  ∀ i ∈ List.range p.schedule.code.size, increases base stop i p.schedule.code[i]!

private theorem Increasing.at_ (proof : Increasing p base stop) (hit : p.read i = some ins) : increases base stop i ins := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  simpa only [getElem!_pos p.schedule.code i bound,eq] using proof i (List.mem_range.mpr bound)

theorem Increasing.previous (inc : Increasing p base stop)
    (tick : SourceTick p q policy i s before j t log) (started : base < j) (here : j ≤ stop) : base ≤ i ∧ i ≤ j := by
  cases tick with
  | stay | localTransfer => exact ⟨Nat.le_of_lt started,Nat.le_refl _⟩
  | jump site =>
    obtain ⟨lo,lt⟩ := inc.at_ site started here
    exact ⟨lo,Nat.le_of_lt lt⟩
  | act site run =>
    have h := inc.at_ site
    split at started <;> rename_i mode <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at here ⊢
    · obtain ⟨lo,lt⟩ := h.1 started here
      exact ⟨lo,Nat.le_of_lt lt⟩
    · obtain ⟨lo,lt⟩ := h.2 started here
      exact ⟨lo,Nat.le_of_lt lt⟩

/-- The current run inside a checked region starts at its entry,
    even if an enclosing loop has visited the same region before. -/
theorem Increasing.segment (inc : Increasing p base stop)
    (run : Projected p q policy initial i s log) (active : Within base stop i) :
    ∃ trail, Segment p q policy initial base i s log trail := by
  induction run with
  | start => exact ⟨_,.begin_ (Nat.eq_zero_of_le_zero active.1).symm .start⟩
  | @jump k s events dst prior hit ih =>
    by_cases entry : dst = base
    · exact ⟨_,.begin_ entry (.jump prior hit)⟩
    obtain ⟨lo,lt⟩ := inc.at_ hit (Nat.lt_of_le_of_ne active.1 (Ne.symm entry)) active.2
    obtain ⟨trail,seg⟩ := ih ⟨lo,Nat.le_trans (Nat.le_of_lt lt) active.2⟩
    exact ⟨_,.jump seg hit lt⟩
  | @act k s events op y n e ok t prior hit act ih =>
    by_cases entry : (if ok then y else n) = base
    · exact ⟨_,.begin_ entry (.act prior hit act)⟩
    have step : Progress base stop k (if ok then y else n) := by
      split <;> first | exact (inc.at_ hit).1 | exact (inc.at_ hit).2
    obtain ⟨lo,lt⟩ := step (Nat.lt_of_le_of_ne active.1 (Ne.symm entry)) active.2
    obtain ⟨trail,seg⟩ := ih ⟨lo,Nat.le_trans (Nat.le_of_lt lt) active.2⟩
    exact ⟨_,.act seg hit act lt⟩
  | localTransfer _ ok_ act ih =>
    obtain ⟨trail,seg⟩ := ih active
    exact ⟨_,.transfer seg ok_ act⟩

abbrev Test (p : Program) (q : CheckedProc) (policy : RunPolicy) (width : Nat) (m : Checkpoint) :=
  m.Valid width (Edge p.graph q.decl p.read (emitted p q) policy)

structure Recording (p : Program) (q : CheckedProc) (policy : RunPolicy) (initial : Slots) (base i : Nat)
    (current : Visit) (trail : Trail) (get : Nat → Visit) : Prop where
  lookup : Points (Test p q policy initial.size) (Projected p q policy initial) i current get
  member : ∀ m, Test p q policy initial.size m → base ≤ m.first → m.live i →
    (m.first,get m.first) ∈ (i,current)::trail

namespace Recording
variable {a b : Visit} {ls rs : Trail} {get : Nat → Visit}

private theorem extend (r : Recording p q policy initial base i a ls get)
    (size : a.slots.size = initial.size) (edge : Edge p.graph q.decl p.read (emitted p q) policy i a.slots j b.slots)
    (past : Projected p q policy initial j b.slots b.events) (ordered : a.events <+: b.events)
    (keep : ∀ row ∈ (i,a)::ls, row.1 ≠ j → row ∈ rs) :
    Recording p q policy initial base j b rs (replacement get j b) := by
  refine ⟨r.lookup.extend size edge past ordered,?_⟩
  intro m valid first at_
  by_cases head : m.first = j
  · simp [head,replacement]
  · have prev := (valid size edge (Nat.lt_of_le_of_ne at_.1 head) at_.2).1
    have earlier := keep _ (r.member _ valid first prev) head
    rw [replacement,if_neg head]
    exact .tail _ earlier
end Recording

/-- All requested checkpoints inside the segment use its actual
    pre-instruction frames in a single observation record. -/
theorem Segment.recording (walk : Segment p q policy initial base i s log seen) :
    ∃ get, Recording p q policy initial base i ⟨s,log⟩ seen get := by
  induction walk with
  | begin_ where_ past =>
    obtain ⟨get,record,here⟩ := past.pointsHere
    refine ⟨get,record,?_⟩
    intro m _ first live
    have eq := live.1
    rw [←where_] at first
    rw [Nat.le_antisymm eq first,here]
    exact .head _
  | jump prev hit lt ih =>
    obtain ⟨get,r⟩ := ih
    exact ⟨_,r.extend prev.history.size (.jump hit) (.jump prev.history hit) (by simp) (fun _ mem _ => mem)⟩
  | act prev hit op lt ih =>
    obtain ⟨get,r⟩ := ih
    exact ⟨_,r.extend prev.history.size (.act hit op) (.act prev.history hit op) (List.prefix_append ..) (fun _ mem _ => mem)⟩
  | transfer prev permit op ih =>
    obtain ⟨get,r⟩ := ih
    refine ⟨_,r.extend prev.history.size (.insert permit op) (.localTransfer prev.history permit op) (List.prefix_append ..) ?_⟩
    intro row mem diff
    rcases List.mem_cons.mp mem with rfl|h
    · exact (diff rfl).elim
    · exact h

end Vive.Compiler.Correspondence.Frame.Order
