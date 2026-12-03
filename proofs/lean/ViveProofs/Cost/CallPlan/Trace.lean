-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.CallPlan

/-! Decompose the explicit DFS stack into complete body visits and parent resumptions. -/
namespace ViveProofs.Cost.CallPlan

open Vive.Surface.CallPlan Vive.Surface.CallPlan.Traversal

abbrev initial (g : Calls) (entry : String) := Cursor.start entry (g.getD entry #[])

/-- One visit to a body. Each occurrence either names an external,
    an active ancestor, a completed body or a fresh callee. The final
    count is the one returned to the suspended parent. -/
inductive Scan (g : Calls) : Reachability → Cursor → Nat → Reachability → Type where
  | done (stop : c.pos = 0) : Scan g s c c.total (publish s c)
  | outside (more : c.pos ≠ 0) (external_ : g[child c]? = none)
      (rest : Scan g s (c.advance 0) n out) : Scan g s c n out
  | active (more : c.pos ≠ 0) (here : g[child c]? = some xs) (seen : s.counts[child c]? = some 0)
      (rest : Scan g (cycle (charge s (child c))) (c.advance cap) n out) : Scan g s c n out
  | cached (more : c.pos ≠ 0) (here : g[child c]? = some xs) (seen : s.counts[child c]? = some (k+1))
      (rest : Scan g (charge s (child c)) (c.advance (k+1)) n out) : Scan g s c n out
  | fresh (more : c.pos ≠ 0) (here : g[child c]? = some xs) (seen : s.counts[child c]? = none)
      (inside : Scan g (mark (charge s (child c)) (child c)) (.start (child c) xs) v mid)
      (rest : Scan g mid (c.advance v) n out) : Scan g s c n out

private def Returns (g : Calls) : List Cursor → Nat → Reachability → Reachability → Prop
  | [], _, mid, out => mid = out
  | p :: ps, v, mid, out => ∃ k w, Nonempty (Scan g mid (p.advance v) k w) ∧ Returns g ps k w out

private theorem step (more : c.pos ≠ 0) : walk g c ps s =
    match g[child c]? with
    | none => walk g (c.advance 0) ps s
    | some xs =>
      let paid := charge s (child c)
      match s.counts[child c]? with
      | none => walk g (.start (child c) xs) (c::ps) (mark paid (child c))
      | some 0 => walk g (c.advance cap) ps (cycle paid)
      | some (v+1) => walk g (c.advance (v+1)) ps paid := by
  rw [walk,dif_neg more]
  dsimp only
  split <;> rename_i eq <;> simp only [eq]
  split <;> rename_i hit <;> simp only [hit]

private theorem scanning (g : Calls) (c : Cursor) (ps : List Cursor) (s : Reachability) :
    ∃ k w, Nonempty (Scan g s c k w) ∧ Returns g ps k w (walk g c ps s) := by
  induction c,ps,s using walk.induct g with
  | case1 c s stop =>
    rw [walk,dif_pos stop]
    exact ⟨_,_,⟨.done stop⟩,rfl⟩
  | case2 c s stop out p ps ih =>
    rw [walk,dif_pos stop]
    exact ⟨_,_,⟨.done stop⟩,ih⟩
  | case3 c ps s more n outside ih =>
    rw [step more]
    dsimp only [n] at outside
    simp only [outside]
    obtain ⟨k,w,⟨run⟩,back⟩ := ih
    exact ⟨k,w,⟨.outside more outside run⟩,back⟩
  | case4 c ps s more n kids here paid unseen ih =>
    rw [step more]
    dsimp only [n] at here unseen
    simp only [here,unseen]
    obtain ⟨_,_,⟨inner⟩,k,w,⟨run⟩,back⟩ := ih
    exact ⟨k,w,⟨.fresh more here unseen inner run⟩,back⟩
  | case5 c ps s more n kids here paid active ih =>
    rw [step more]
    dsimp only [n] at here active
    simp only [here,active]
    obtain ⟨k,w,⟨run⟩,back⟩ := ih
    exact ⟨k,w,⟨.active more here active run⟩,back⟩
  | case6 c ps s more n kids here paid k cached ih =>
    rw [step more]
    dsimp only [n] at here cached
    simp only [here,cached]
    obtain ⟨k,w,⟨run⟩,back⟩ := ih
    exact ⟨k,w,⟨.cached more here cached run⟩,back⟩

theorem scanned (g : Calls) (entry : String) :
    ∃ n, Nonempty (Scan g (mark {} entry) (initial g entry) n (analyze g entry)) := by
  obtain ⟨n,_,h,rfl⟩ := scanning g (initial g entry) [] (mark {} entry)
  exact ⟨n,h⟩

def Bounded (i : Nat) := 0 < i ∧ i ≤ cap

theorem Bounded.add (h : Bounded i) (j : Nat) : Bounded (min cap (i+j)) := by
  unfold Bounded at *; omega

structure Ready (g : Calls) (c : Cursor) : Prop where
  source : c.children = g.getD c.name #[]
  inside : c.pos ≤ c.children.size
  total : Bounded c.total

theorem Ready.initial (g : Calls) (entry : String) : Ready g (initial g entry) := ⟨rfl,Nat.le_refl _,by change 0 < 1 ∧ 1 ≤ cap; decide⟩

theorem Ready.start {g : Calls} (known : g[n]? = some xs) : Ready g (.start n xs) := by
  have good := Ready.initial g n
  simpa only [CallPlan.initial,Std.HashMap.getD_eq_getD_getElem?,known,Option.getD_some] using good

theorem Ready.advance (h : Ready g c) (x) : Ready g (c.advance x) :=
  ⟨h.source,Nat.le_trans (Nat.sub_le _ _) h.inside,h.total.add x⟩

abbrev known (s : Reachability) (n : String) := (s.counts[n]?).isSome
abbrev marked (s : Reachability) (n : String) := s.counts[n]? = some 0
abbrev visited (s : Reachability) (n : String) := ∃ k, s.counts[n]? = some (k+1)

theorem mark_here (s) (x) : marked (mark s x) x := Std.HashMap.getElem?_insert_self

variable {x y : String}

theorem apart {s : Reachability} (has : s.counts[x]? = some k) (miss : s.counts[y]? = none) : y ≠ x := by
  intro h; rw [h,has] at miss; contradiction

theorem mark_keeps {s : Reachability} (has : s.counts[x]? = some k) (miss : s.counts[y]? = none) :
    (mark (charge s y) y).counts[x]? = some k := by
  simp [mark,charge,Std.HashMap.getElem?_insert,apart has miss,has]

namespace Scan

theorem bounded (run : Scan g s c n out) (start : Bounded c.total) : Bounded n := by
  induction run with
  | done => exact start
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih | fresh _ _ _ _ _ _ ih => exact ih (start.add _)

theorem owner (run : Scan g s c n out) : out.counts[c.name]? = some n := by
  induction run with
  | done => exact Std.HashMap.getElem?_insert_self
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih | fresh _ _ _ _ _ _ ih => exact ih

theorem keeps (run : Scan g s c n out) (has : s.counts[x]? = some k) (distinct : c.name ≠ x) : out.counts[x]? = some k := by
  induction run with
  | done => simp [publish,Std.HashMap.getElem?_insert,distinct,has]
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih => exact ih has distinct
  | fresh _ _ free _ _ one next => exact next (one (mark_keeps has free) (apart has free)) distinct

theorem parked {s : Reachability} (sub : Scan g (mark (charge s y) y) (.start y xs) n out)
    (has : s.counts[x]? = some k) (free : s.counts[y]? = none) : out.counts[x]? = some k :=
  sub.keeps (mark_keeps has free) (apart has free)

theorem preserves (run : Scan g s c n out) (seen : known s x) : known out x := by
  obtain ⟨k,look⟩ := Option.isSome_iff_exists.mp seen
  by_cases same : c.name = x
  · subst x; rw [known,run.owner]; rfl
  rw [known,run.keeps look same]; rfl

theorem active_before (run : Scan g s c n out) (start : Bounded c.total) (hit : marked out x) : marked s x ∧ c.name ≠ x := by
  induction run with
  | done =>
    simp only [marked,publish,Std.HashMap.getElem?_insert] at hit
    split at hit
    · have := Option.some.inj hit
      have := start.1
      omega
    rename_i ne
    exact ⟨hit,mt beq_iff_eq.mpr ne⟩
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih => exact ih (start.add _) hit
  | fresh _ present _ _ _ inner rest =>
    obtain ⟨before,diff⟩ := rest (start.add _) hit
    obtain ⟨old,ne⟩ := inner (Ready.start present).total before
    simp only [Cursor.start] at ne
    exact ⟨by simpa [marked,mark,charge,Std.HashMap.getElem?_insert,ne] using old,diff⟩

theorem sticky (run : Scan g s c n out) : s.recursive → out.recursive := by
  induction run with
  | done => exact id
  | outside _ _ _ ih | cached _ _ _ _ ih => exact ih
  | active _ _ _ _ ih => exact fun _ => ih rfl
  | fresh _ _ _ _ _ inner rest => exact fun h => rest (inner h)

def published : Scan g s c n out → List String
  | .done _ => [c.name]
  | .outside _ _ rest | .active _ _ _ rest | .cached _ _ _ rest => rest.published
  | .fresh _ _ _ inner rest => inner.published ++ rest.published

theorem publications (run : Scan g s c n out) : out.order.toList = s.order.toList ++ run.published := by
  induction run with
  | done => simp [published,publish]
  | outside _ _ _ ih | active _ _ _ _ ih | cached _ _ _ _ ih => exact ih
  | fresh _ _ _ _ _ inner rest => rw [rest,inner,published,List.append_assoc]; rfl

end Scan

end ViveProofs.Cost.CallPlan
