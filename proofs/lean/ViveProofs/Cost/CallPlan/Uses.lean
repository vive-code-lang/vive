-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.CallPlan.Work

/-! Count each authored internal call exactly once for each published caller. -/
namespace ViveProofs.Cost.CallPlan

open Vive.Surface.CallPlan Vive.Surface.CallPlan.Traversal

open Worklist (weight)

/-- Multiplicity matters, so keep the sequence of internal occurrences. -/
def children (g : Calls) (n : String) := (g.getD n #[]).toList.filter g.contains

def waiting (g : Calls) (c : Cursor) := (c.children.toList.take c.pos).filter g.contains

theorem full (g : Calls) (n : String) : waiting g (initial g n) = children g n := by
  simp [waiting,initial,Cursor.start,children]

theorem initial_eq {g : Calls} (here : g[n]? = some xs) : initial g n = Cursor.start n xs := by
  simp [initial,Std.HashMap.getD_eq_getD_getElem?,here]

theorem full_of_hit {g : Calls} (here : g[n]? = some xs) : waiting g (.start n xs) = children g n := by
  rw [←initial_eq here,full]

private theorem peel (ready : Ready g c) (more : c.pos ≠ 0) (k : Nat) :
    waiting g c = waiting g (c.advance k) ++ [child c].filter g.contains := by
  have hi : c.pos-1 < c.children.size := by have := ready.inside; omega
  have row := List.take_succ_eq_append_getElem (l := c.children.toList) (i := c.pos-1) (by simpa using hi)
  rw [show c.pos - 1 + 1 = c.pos by omega,Array.getElem_toList hi] at row
  unfold waiting
  rw [row,List.filter_append,child,getElem!_pos c.children (c.pos-1) hi]
  rfl

theorem selected (ready : Ready g c) (more : c.pos ≠ 0) (has : g[child c]? = some xs) (k : Nat) :
    waiting g c = waiting g (c.advance k) ++ [child c] := by
  rw [peel ready more k]
  simp [Std.HashMap.contains_eq_isSome_getElem?,has]

theorem omitted (ready : Ready g c) (more : c.pos ≠ 0) (off : g[child c]? = none) :
    waiting g c = waiting g (c.advance 0) := by
  rw [peel ready more 0]
  simp [Std.HashMap.contains_eq_isSome_getElem?,off]

theorem selects (valid : Ready g c) (more : c.pos ≠ 0) (has : g[child c]? = some xs) :
    child c ∈ children g c.name := by
  have row := selected valid more has 0
  have h : child c ∈ waiting g c := by rw [row]; simp
  obtain ⟨mem,ok⟩ := List.mem_filter.mp h
  apply List.mem_filter.mpr
  rw [←valid.source]
  exact ⟨List.mem_of_mem_take mem,ok⟩

abbrev uses (s : Reachability) (x : String) := s.uses.getD x 0

def multiplicity (g : Calls) (target caller : String) := (children g caller).count target

theorem bump (s : Reachability) (n x : String) : uses (charge s n) x = uses s x + [n].count x := by
  by_cases h : n = x
  · subst n; simp [uses,charge,Std.HashMap.getD_alter,Std.HashMap.getD_eq_getD_getElem?]
  simp [uses,charge,Std.HashMap.getD_alter,h,Ne.symm h]

theorem Scan.tally (run : Scan g s c k out) (r : Ready g c) (x : String) :
    uses out x + multiplicity g x c.name =
      uses s x + weight (multiplicity g x) run.published + (waiting g c).count x := by
  induction run with
  | done stop => simp [publish,published,uses,waiting,stop]
  | outside more off _ ih =>
    rw [omitted r more off]
    exact ih (r.advance _)
  | active more here _ _ ih =>
    have next := ih (r.advance _)
    rw [selected r more here cap,List.count_append]
    simp only [published]
    simp only [show ∀ s, uses (cycle s) x = uses s x from fun _ => rfl,bump] at next
    simp only [Cursor.advance] at *
    omega
  | @cached c xs h s n out more here _ _ ih =>
    have next := ih (r.advance _)
    rw [selected r more here (h+1),List.count_append]
    simp only [published]
    rw [bump] at next
    simp only [Cursor.advance] at *
    omega
  | @fresh c xs s v mid n out more here _ _ _ inner rest =>
    have body := inner (Ready.start here)
    have next := rest (r.advance _)
    rw [full_of_hit here] at body
    simp only [show ∀ s n, uses (mark s n) x = uses s x from fun _ _ => rfl,bump,Cursor.start] at body
    rw [selected r more here v,List.count_append]
    simp only [published,Worklist.weight_append]
    simp only [Cursor.advance] at next ⊢
    simp only [multiplicity] at body
    omega

theorem use_count (g : Calls) (entry x : String) :
    uses (analyze g entry) x = weight (multiplicity g x) (analyze g entry).order.toList := by
  obtain ⟨_,⟨run⟩⟩ := scanned g entry
  have eq := run.tally (Ready.initial g entry) x
  rw [full] at eq
  change uses (analyze g entry) x + multiplicity g x entry =
    uses {} x + weight _ run.published + multiplicity g x entry at eq
  have nil_ : uses {} x = 0 := by simp [uses]
  rw [nil_,Nat.zero_add] at eq
  have same : run.published = (analyze g entry).order.toList := run.publications.symm
  rw [same] at eq
  exact Nat.add_right_cancel eq

private theorem distinct {s : Reachability} {x y : String} (found : s.counts[y]? = some k) (miss : ¬known s x) : y ≠ x := by
  intro eq
  subst x
  exact miss (Option.isSome_iff_exists.mpr ⟨k,found⟩)

private theorem other {x : String} (ne : n ≠ x) : (charge s n).uses[x]? = s.uses[x]? := by
  simp [charge,Std.HashMap.getElem?_alter,ne]

theorem Scan.untouched (run : Scan g s c n out) (absent : ¬known out x) : out.uses[x]? = s.uses[x]? := by
  induction run with
  | done => rfl
  | outside _ _ _ ih => exact ih absent
  | active _ _ seen rest ih | cached _ _ seen rest ih =>
    exact (ih absent).trans (other (distinct seen (mt rest.preserves absent)))
  | fresh _ _ _ nested rest inner next =>
    have mid := mt rest.preserves absent
    exact ((next absent).trans (inner mid)).trans (other (distinct nested.owner mid))

theorem untouched {g : Calls} (absent : x ∉ (analyze g entry).order.toList) : (analyze g entry).uses[x]? = none := by
  obtain ⟨_,⟨run⟩⟩ := scanned g entry
  rw [run.untouched (mt present.mpr absent)]; simp [mark]

theorem uncharged {g : Calls} (absent : x ∉ (analyze g entry).order.toList) : uses (analyze g entry) x = 0 := by
  simp only [uses,Std.HashMap.getD_eq_getD_getElem?,untouched absent,Option.getD_none]

end ViveProofs.Cost.CallPlan
