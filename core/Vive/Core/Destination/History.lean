-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Destination

namespace Vive.Core.Destination

/-- Each logical ticket place has its own identity, including across workers. -/
abbrev Tickets := Nat → Option Nat

def assign (t : Tickets) (who : Nat) (value : Option Nat) : Tickets :=
  fun other => if other = who then value else t other

/-- The live tickets name exactly the reserved cells, each exactly once. -/
structure Covers (cells : Array (Cell α)) (t : Tickets) : Prop where
  held : ∀ {w i}, t w = some i → cells[i]? = some .reserved
  claimed : ∀ {i}, cells[i]? = some .reserved → ∃ w, t w = some i
  unique : ∀ {v w i}, t v = some i → t w = some i → v = w

theorem empty_covers (n : Nat) :
    Covers (Array.replicate n (.vacant : Cell α)) (fun _ => none) := by
  constructor
  · simp
  · intro i h
    obtain ⟨bound, hit⟩ := Array.getElem?_eq_some_iff.mp h
    simp at hit
  · simp

/-- Frame changes projected from one Reference instruction. Settlement
    does not assume a reserved cell. That fact follows from its history. -/
inductive Change : Array (Cell α) → Option Nat → Array (Cell α) → Option Nat → Option (Nat × α) → Prop where
  | refused : Change cells none cells none none
  | issue (hit : claim? cells i = some next) : Change cells none next (some i) none
  | settle (value : Option α) : Change cells (some i) (settle cells i value) none (value.map (i,·))

private theorem same (t : Tickets) (w : Nat) (v : Option Nat) : assign t w v w = v := by
  simp [assign]
private theorem elsewhere (t : Tickets) (w : Nat) (v : Option Nat) (h : j ≠ w) :
    assign t w v j = t j := by simp [assign,h]

variable {α : Type} {cells next : Array (Cell α)} {i j : Nat}

private theorem claim_other (hit : claim? cells i = some next) (away : i ≠ j) :
    next[j]? = cells[j]? := by
  unfold claim? at hit
  split at hit
  · cases Option.some.inj hit
    exact Array.getElem?_setIfInBounds_ne away
  · cases hit

theorem Covers.issue (inv : Covers cells t) (free : t w = none)
    (hit : claim? cells i = some next) :
    Covers next (assign t w (some i)) := by
  obtain ⟨vacant,occupied⟩ := reserved hit
  have away {b j} (held : t b = some j) : i ≠ j := by
    intro eq
    subst j
    have bad := inv.held held
    rw [vacant] at bad
    cases bad
  constructor
  · intro b j h
    by_cases eq : b = w
    · subst b
      rw [same] at h
      cases Option.some.inj h
      exact occupied
    rw [elsewhere _ _ _ eq] at h
    rw [claim_other hit (away h)]
    exact inv.held h
  · intro j h
    by_cases eq : i = j
    · subst j
      exact ⟨w,same ..⟩
    rw [claim_other hit eq] at h
    obtain ⟨b,h⟩ := inv.claimed h
    have other : b ≠ w := by rintro rfl; rw [free] at h; cases h
    exact ⟨b,by rwa [elsewhere _ _ _ other]⟩
  · intro b c j hb hc
    by_cases first : b = w <;> by_cases second : c = w
    · exact first.trans second.symm
    · rw [first,same] at hb
      rw [elsewhere _ _ _ second] at hc
      exact (away hc (Option.some.inj hb)).elim
    · rw [second,same] at hc
      rw [elsewhere _ _ _ first] at hb
      exact (away hb (Option.some.inj hc)).elim
    · rw [elsewhere _ _ _ first] at hb
      rw [elsewhere _ _ _ second] at hc
      exact inv.unique hb hc

theorem Covers.settle (inv : Covers cells t) (owned : t w = some i) (value : Option α) :
    Covers (settle cells i value) (assign t w none) := by
  have bound := (Array.getElem?_eq_some_iff.mp (inv.held owned)).1
  have old {b j} (h : assign t w none b = some j) : b ≠ w ∧ t b = some j := by
    have diff : b ≠ w := by rintro rfl; rw [same] at h; cases h
    exact ⟨diff, by rwa [elsewhere _ _ _ diff] at h⟩
  constructor
  · intro b j h
    obtain ⟨diff,h⟩ := old h
    have away : i ≠ j := by rintro rfl; exact diff (inv.unique h owned)
    rw [settle_other away]
    exact inv.held h
  · intro j h
    have away : i ≠ j := by
      intro eq
      subst j
      cases value <;> simp [Destination.settle,bound] at h
    rw [settle_other away] at h
    obtain ⟨b,h⟩ := inv.claimed h
    have other : b ≠ w := by
      intro e
      rw [e,owned] at h
      exact away (Option.some.inj h)
    exact ⟨b,by rwa [elsewhere _ _ _ other]⟩
  · intro b c j hb hc
    exact inv.unique (old hb).2 (old hc).2

theorem Covers.advance (inv : Covers cells t) (change : Change cells (t w) next after publication) :
    Covers next (assign t w after) ∧ next.size = cells.size := by
  generalize active : t w = before at change
  cases change with
  | refused =>
    have h : assign t w none = t := by
      funext b
      by_cases eq : b = w <;> simp [assign, eq, active]
    rw [h]
    exact ⟨inv, rfl⟩
  | issue hit =>
    refine ⟨inv.issue active hit, ?_⟩
    unfold claim? at hit
    split at hit
    · cases Option.some.inj hit; simp
    · cases hit
  | settle value =>
    exact ⟨inv.settle active value, by simp [Destination.settle]⟩

/-- Publication is the only way to add a resident, and cannot overwrite one. -/
theorem Covers.publications (inv : Covers cells t)
    (change : Change cells (t w) next after publication) :
    (next[j]? = some (.filled v) ↔ publication = some (j,v) ∨ cells[j]? = some (.filled v)) ∧
    (publication = some (j,v) → t w = some j) := by
  generalize active : t w = before at change
  cases change with
  | refused => simp
  | @issue i next hit =>
    by_cases eq : i = j
    · subst j
      simp [(reserved hit).1, (reserved hit).2]
    · simp [claim_other hit eq]
  | @settle i payload =>
    by_cases eq : i = j
    · subst j
      have held := inv.held active
      have bound := (Array.getElem?_eq_some_iff.mp held).1
      cases payload <;> simp [Destination.settle, held, bound]
    · cases payload <;> simp [eq, settle_other eq]

def occupied (x : Cell α) : Bool :=
  match x with | .filled _ => true | _ => false

/-- Readers first enter when all tickets have settled. Until then the
    membership byte only answers whether a claim could succeed. -/
def unavailable : Cell α → Bool
  | .vacant => false
  | _ => true

theorem Covers.fill_unchanged (inv : Covers cells t) (ticket : t w = some i) (x : α) (k : Nat) :
    ((Destination.settle cells i (some x))[k]?).map unavailable = (cells[k]?).map unavailable := by
  by_cases h : i = k
  · subst k
    have hit := inv.held ticket
    have bound := (Array.getElem?_eq_some_iff.mp hit).1
    simp [Destination.settle,hit,bound,unavailable]
  · rw [settle_other h]

theorem Covers.after_join (inv : Covers cells t) (joined : ∀ w, t w = none)
    (hit : cells[i]? = some x) : unavailable x = occupied x := by
  cases x
  · rfl
  · obtain ⟨w,held⟩ := inv.claimed hit
    simp [joined] at held
  · rfl

theorem Covers.count (inv : Covers cells t)
    (change : Change cells (t w) next after publication) :
    next.countP occupied = cells.countP occupied + publication.toList.length := by
  generalize active : t w = before at change
  cases change with
  | refused => simp
  | @issue i next hit =>
    obtain ⟨bound,old⟩ := Array.getElem?_eq_some_iff.mp (reserved hit).1
    unfold claim? at hit
    split at hit
    · cases Option.some.inj hit
      simp [Array.setIfInBounds,bound,Array.countP_set,old,occupied]
    · cases hit
  | @settle i value =>
    obtain ⟨bound,old⟩ := Array.getElem?_eq_some_iff.mp (inv.held active)
    cases value <;> simp [Destination.settle,Array.setIfInBounds,bound,Array.countP_set,old,occupied]

private theorem count_fold (cells : List (Option α)) (start : Nat) :
    cells.foldl (fun n v => if v.isSome then n+1 else n) start =
      start + cells.countP Option.isSome := by
  induction cells generalizing start with
  | nil => simp
  | cons a rest ih => cases a <;> simp [ih, Nat.add_assoc,Nat.add_comm]

theorem finish_count (cells : Array (Cell α)) :
    (finish cells).foldl (fun n v => if v.isSome then n+1 else n) 0 = cells.countP occupied := by
  rw [← Array.foldl_toList,count_fold,Nat.zero_add,Array.countP_toList]
  unfold finish
  rw [Array.countP_map]
  congr 1
  funext x
  cases x <;> rfl

end Vive.Core.Destination
