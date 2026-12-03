-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.CallPlan.Trace
import ViveProofs.Cost.Worklist

/-! The postorder ledger publishes each reached body once. Work counts
    row lookups, including repeated and external occurrences, and live cursors. -/
namespace ViveProofs.Cost.CallPlan

open Vive.Surface.CallPlan Vive.Surface.CallPlan.Traversal

def Ledger (s : Reachability) :=
  s.order.toList.Nodup ∧ (∀ x, x ∈ s.order.toList ↔ visited s x) ∧ ∀ (x : String) k, s.counts[x]? = some k → k ≤ cap

theorem Ledger.empty : Ledger {} := by simp [Ledger,visited]

variable {x : String}

theorem Ledger.start (h : Ledger s) (fresh : s.counts[x]? = none) : Ledger (mark s x) := by
  refine ⟨h.1,fun y => ?_,fun y k hit => ?_⟩
  · have old := h.2.1 y
    by_cases same : x = y
    · subst y; simpa [mark,visited,fresh] using old
    simpa [mark,visited,Std.HashMap.getElem?_insert,same] using old
  by_cases same : x = y
  · subst y; rw [mark,Std.HashMap.getElem?_insert_self] at hit
    cases Option.some.inj hit
    exact Nat.zero_le _
  apply h.2.2 y k
  simpa [mark,Std.HashMap.getElem?_insert,same] using hit

theorem Ledger.finish {c : Cursor} (h : Ledger s) (active : marked s c.name) (size : Bounded c.total) : Ledger (publish s c) := by
  have missing : c.name ∉ s.order.toList := by
    intro hit
    obtain ⟨k,done_⟩ := (h.2.1 _).mp hit
    rw [active] at done_
    simp at done_
  refine ⟨?_,fun y => ?_,fun y k hit => ?_⟩
  · simp only [publish,Array.push_toList,List.Nodup,List.pairwise_append]
    exact ⟨h.1,by simp,fun x hx y hy eq => missing ((eq.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
  · by_cases same : c.name = y
    · subst y
      have pos := size.1
      have yes : visited (publish s c) c.name := by
        refine ⟨c.total-1,?_⟩
        simp only [publish,Std.HashMap.getElem?_insert_self,Option.some.injEq]; omega
      exact iff_of_true (by simp [publish]) yes
    simpa [publish,visited,Std.HashMap.getElem?_insert,same,Ne.symm same] using h.2.1 y
  by_cases same : c.name = y
  · subst y; rw [publish,Std.HashMap.getElem?_insert_self] at hit
    cases Option.some.inj hit
    exact size.2
  apply h.2.2 y k
  simpa [publish,Std.HashMap.getElem?_insert,same] using hit

theorem Scan.ledger (run : Scan g s c n out) (state : Ledger s) (open_ : marked s c.name) (size : Bounded c.total) : Ledger out := by
  induction run with
  | done => exact state.finish open_ size
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih => exact ih state open_ (size.add _)
  | fresh _ here free nested _ inner next =>
    exact next (inner (state.start free) (mark_here ..) (Ready.start here).total) (nested.parked open_ free) (size.add _)

theorem inventory (g : Calls) (entry : String) :
    Ledger (analyze g entry) ∧ ∀ x, ¬marked (analyze g entry) x := by
  obtain ⟨n,⟨scan⟩⟩ := scanned g entry
  have size := (Ready.initial g entry).total
  refine ⟨scan.ledger (Ledger.empty.start (by simp)) (mark_here ..) size,fun x marked_ => ?_⟩
  obtain ⟨known,distinct⟩ := scan.active_before size marked_
  change entry ≠ x at distinct
  simp [marked,mark,Std.HashMap.getElem?_insert,distinct] at known

theorem present {g : Calls} {entry : String} :
    x ∈ (analyze g entry).order.toList ↔ known (analyze g entry) x := by
  obtain ⟨h,no⟩ := inventory g entry
  rw [h.2.1]
  constructor
  · rintro ⟨k,hit⟩; rw [known,hit]; rfl
  intro mem
  obtain ⟨k,hit⟩ := Option.isSome_iff_exists.mp mem
  cases k
  · exact (no _ hit).elim
  exact ⟨_,hit⟩

theorem root {g : Calls} {entry : String} : entry ∈ (analyze g entry).order.toList := by
  obtain ⟨_,⟨run⟩⟩ := scanned g entry
  exact present.mpr (Option.isSome_iff_exists.mpr ⟨_,run.owner⟩)

theorem of_present {g : Calls} (hit : g[x]? = some v) : x ∈ g := by
  simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,hit]

theorem Scan.domain (run : Scan g s c n out) (mem : x ∈ run.published) : x = c.name ∨ x ∈ g := by
  induction run with
  | done => exact .inl (List.mem_singleton.mp mem)
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih => exact ih mem
  | fresh _ here _ _ _ inner next =>
    rcases List.mem_append.mp mem with lhs | rhs
    · right
      rcases inner lhs with rfl | known
      · exact of_present here
      · exact known
    exact next rhs

theorem domain {g : Calls} {entry} (mem : x ∈ (analyze g entry).order.toList) : x = entry ∨ x ∈ g := by
  obtain ⟨_,⟨run⟩⟩ := scanned g entry
  rw [run.publications] at mem
  exact run.domain mem

open Worklist (weight)

def degree (g : Calls) (n : String) := (g.getD n #[]).size

/-- The entry can be absent from the index. It then contributes one
    body and has no children. -/
def vertices (g : Calls) (entry : String) := if g.contains entry then g.size else g.size + 1

def occurrences (g : Calls) := weight (degree g) g.keys

namespace Scan

/-- Charge one lookup of the callee's row for every authored occurrence. -/
def probes : Scan g s c n out → Nat
  | .done _ => 0
  | .outside _ _ rest | .active _ _ _ rest | .cached _ _ _ rest => 1 + rest.probes
  | .fresh _ _ _ inner rest => 1 + inner.probes + rest.probes

/-- Count the current cursor and its suspended parents. -/
def height : Scan g s c n out → Nat
  | .done _ => 1
  | .outside _ _ rest | .active _ _ _ rest | .cached _ _ _ rest => rest.height
  | .fresh _ _ _ inner rest => max (1 + inner.height) rest.height

theorem height_bound (run : Scan g s c n out) : 0 < run.height ∧ run.height ≤ run.published.length := by
  induction run with
  | done => simp [height,published]
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih => exact ih
  | fresh _ _ _ _ _ inner rest => simp only [height,published,List.length_append]; omega

theorem charged (run : Scan g s c n out) : run.probes + degree g c.name = weight (degree g) run.published + c.pos := by
  induction run with
  | done stop => simp [probes,published,stop]
  | outside more _ _ ih | active more _ _ _ ih | cached more _ _ _ ih =>
    simp only [Cursor.advance] at ih
    simp only [probes,published]
    omega
  | fresh more here _ _ _ inner rest =>
    simp only [Cursor.start,degree,Std.HashMap.getD_eq_getD_getElem?,here,Option.getD_some] at inner
    simp only [Cursor.advance] at rest
    simp only [probes,published,Worklist.weight_append]
    omega

end Scan

theorem body_budget (g : Calls) (entry : String) : (analyze g entry).order.size ≤ vertices g entry := by
  have h := (inventory g entry).1.1
  let names := if g.contains entry then g.keys else entry :: g.keys
  have bound : weight (fun _ : String => 1) (analyze g entry).order.toList ≤ weight (fun _ => 1) names := by
    apply Worklist.within h
    intro n hit _
    have m := domain hit
    simp only [names]
    split
    · rename_i e
      exact Std.HashMap.mem_keys.mpr (m.elim (fun same => same ▸ Std.HashMap.mem_iff_contains.mpr e) id)
    · exact List.mem_cons.mpr (m.imp_right Std.HashMap.mem_keys.mpr)
  cases e : g.contains entry <;> simpa [names,vertices,e,Nat.add_comm,Std.HashMap.length_keys] using bound

theorem edge_budget (g : Calls) (entry : String) : weight (degree g) (analyze g entry).order.toList ≤ occurrences g := by
  apply Worklist.within (inventory g entry).1.1
  intro x _ pos
  apply Std.HashMap.mem_keys.mpr
  cases h : g[x]?
  · simp [degree,Std.HashMap.getD_eq_getD_getElem?,h] at pos
  exact of_present h

/-- Exact body publications and edge probes of the planner, including
    repeated and external calls. Cycles consume the same linear budget. -/
theorem work (g : Calls) (entry : String) :
    let r := analyze g entry
    ∃ k, ∃ run : Scan g (mark {} entry) (initial g entry) k r,
      run.published = r.order.toList ∧ run.probes = weight (degree g) r.order.toList ∧
      run.probes ≤ occurrences g ∧ run.height ≤ run.published.length ∧ run.published.length ≤ vertices g entry := by
  obtain ⟨k,⟨run⟩⟩ := scanned g entry
  have sent : run.published = (analyze g entry).order.toList := run.publications.symm
  have cost := run.charged
  change run.probes + degree g entry = _ + degree g entry at cost
  rw [sent] at cost
  have eq := Nat.add_right_cancel cost
  exact ⟨k,run,sent,eq,by rw [eq]; exact edge_budget g entry,run.height_bound.2,by rw [sent]; exact body_budget g entry⟩

end ViveProofs.Cost.CallPlan
