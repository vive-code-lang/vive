-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.CallPlan.Uses

/-! The published bodies are precisely the reachable vertices. A detected
    cycle has a reachable back edge and saturates the root estimate. -/
namespace ViveProofs.Cost.CallPlan

open Vive.Surface.CallPlan Vive.Surface.CallPlan.Traversal

inductive Reaches (g : Calls) (entry : String) : String → Prop where
  | root : Reaches g entry entry
  | next : Reaches g entry x → y ∈ children g x → Reaches g entry y

theorem Reaches.trans (a : Reaches g x y) (b : Reaches g y z) : Reaches g x z := by
  induction b with
  | root => exact a
  | next _ e ih => exact ih.next e

theorem Scan.sound (run : Scan g s c n out) (ready : Ready g c) (mem : x ∈ run.published) : Reaches g c.name x := by
  induction run with
  | done => cases List.mem_singleton.mp mem; exact .root
  | outside _ _ _ ih | cached _ _ _ _ ih | active _ _ _ _ ih => exact ih (ready.advance _) mem
  | fresh more here _ _ _ ih next =>
    rcases List.mem_append.mp mem with left | right
    · exact (Reaches.root.next (selects ready more here)).trans (ih (Ready.start here) left)
    exact next (ready.advance _) right

private theorem positive (f : α → Nat) {xs : List α} (mem : n ∈ xs) (pos : 0 < f n) : 0 < Worklist.weight f xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [Worklist.weight_cons]
    rcases List.mem_cons.mp mem with rfl | more
    · omega
    have := ih more
    omega

theorem needs_child {g : Calls} (caller : n ∈ (analyze g entry).order.toList) (e : x ∈ children g n) :
    x ∈ (analyze g entry).order.toList := by
  apply Decidable.byContradiction
  intro miss
  have child_ := uncharged miss
  rw [use_count] at child_
  have := positive (multiplicity g x) caller (List.count_pos_iff.mpr e)
  omega

theorem reachable (g : Calls) (entry x : String) : x ∈ (analyze g entry).order.toList ↔ Reaches g entry x := by
  constructor
  · obtain ⟨_,⟨run⟩⟩ := scanned g entry
    rw [run.publications]
    exact run.sound (Ready.initial g entry)
  intro h
  induction h with
  | root => exact root
  | next _ e ih => exact needs_child ih e

/-- An internal edge closes a nonempty cycle reachable from the entry. -/
def Cyclic (g : Calls) (entry : String) := ∃ x y, Reaches g entry x ∧ y ∈ children g x ∧ Reaches g y x

theorem Cyclic.extend (h : Cyclic g y) (edge : y ∈ children g x) : Cyclic g x := by
  obtain ⟨a,b,path,step,back⟩ := h
  exact ⟨a,b,(Reaches.root.next edge).trans path,step,back⟩

def Ancestors (g : Calls) (s : Reachability) (n : String) := ∀ x, marked s x → Reaches g x n

theorem Ancestors.open_ (h : Ancestors g s n) (edge : y ∈ children g n) : Ancestors g (mark (charge s y) y) y := by
  intro x own
  by_cases eq : y = x
  · cases eq; exact .root
  apply Reaches.next _ edge
  apply h
  simpa [marked,mark,charge,Std.HashMap.getElem?_insert,eq] using own

theorem Ancestors.close (h : Ancestors g s n) (nested : Scan g (mark (charge s y) y) (.start y xs) k mid) :
    Ancestors g mid n := by
  intro x own
  obtain ⟨old,ne⟩ := nested.active_before (by change Bounded 1; exact (Ready.initial g y).total) own
  change y ≠ x at ne
  apply h
  simpa [marked,mark,charge,Std.HashMap.getElem?_insert,ne] using old

theorem Scan.back_edge (run : Scan g s c k out) (ready : Ready g c) (anc : Ancestors g s c.name)
    (prior : s.recursive = false) (hit : out.recursive) : Cyclic g c.name := by
  induction run with
  | done => simp [publish,prior] at hit
  | outside _ _ _ ih | cached _ _ _ _ ih => exact ih (ready.advance _) anc prior hit
  | active more here seen _ _ => exact ⟨_,_,.root,selects ready more here,anc _ seen⟩
  | @fresh c xs s v mid n out more here _ nested _ ih next =>
    have link := selects ready more here
    cases state : mid.recursive
    · exact next (ready.advance _) (anc.close nested) state hit
    exact Cyclic.extend (ih (Ready.start here) (anc.open_ link) prior state) link

theorem recursive_cycle {g : Calls} (hit : (analyze g entry).recursive) : Cyclic g entry := by
  obtain ⟨_,⟨run⟩⟩ := scanned g entry
  refine run.back_edge (Ready.initial g entry) ?_ rfl hit
  intro x own
  by_cases eq : entry = x
  · subst x; exact .root
  simp [marked,mark,Std.HashMap.getElem?_insert,eq] at own

theorem Scan.stays (run : Scan g s c n out) (h : c.total = cap) : n = cap := by
  induction run with
  | done => exact h
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih | fresh _ _ _ _ _ _ ih =>
    apply ih; simp only [Cursor.advance,h]; omega

theorem Scan.limit (run : Scan g s c n out) (prior : s.recursive = false) (hit : out.recursive) : n = cap := by
  induction run with
  | done => simp [publish,prior] at hit
  | outside _ _ _ ih | cached _ _ _ _ ih => exact ih prior hit
  | active _ _ _ rest _ => apply rest.stays; simp only [Cursor.advance]; omega
  | @fresh c xs s v mid n out more _ _ _ tail ih next =>
    cases state : mid.recursive
    · exact next state hit
    apply tail.stays
    simp only [Cursor.advance,ih prior state]; omega

theorem recursive_count {g : Calls} (hit : (analyze g entry).recursive) :
    (analyze g entry).counts[entry]? = some cap := by
  obtain ⟨_,⟨run⟩⟩ := scanned g entry
  exact run.owner.trans (congrArg some (run.limit rfl hit))

end ViveProofs.Cost.CallPlan
