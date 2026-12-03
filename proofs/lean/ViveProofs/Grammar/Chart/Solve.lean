-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Chart.Table

/-!
The depth-first traversal opens each requested site once per pass. A back
edge reads results discovered so far. Another pass follows only when the
table gains an endpoint. In a pass with no growth every opened site is
settled, including the site at the root of a recursive dependency.
-/
namespace ViveProofs.Grammar.Chart
open Std

variable {κ : Type} {δ : κ → Type} {α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]

private structure State (δ : κ → Type) [BEq κ] [Hashable κ] where
  table : Table δ
  seen : HashSet κ := {}
  grew : Bool := false

private def State.lookup (s : State δ) (k : κ) :=
  if s.seen.contains k then some (row s.table k) else none

private def State.enter (s : State δ) (k : κ) := {s with seen := s.seen.insert k}

private def Change (p : Problem δ) (s t : State δ) :=
  (t.table = s.table ∧ t.grew = s.grew) ∨
  (remaining p t.table < remaining p s.table ∧ t.grew = true)

variable {p : Problem δ} {s t u : State δ}

private theorem Change.trans (a : Change p s t) (b : Change p t u) : Change p s u := by
  rcases a with ⟨eq, flag⟩ | ⟨lt, flag⟩ <;> rcases b with ⟨eq', flag'⟩ | ⟨lt', flag'⟩
  · exact .inl ⟨eq'.trans eq, flag'.trans flag⟩
  · exact .inr ⟨eq ▸ lt', flag'⟩
  · exact .inr ⟨eq'.symm ▸ lt, flag'.trans flag⟩
  · exact .inr ⟨Nat.lt_trans lt' lt, flag'⟩

private theorem Change.same (h : Change p s t) (stable : t.grew = false) :
    t.table = s.table ∧ s.grew = false := by
  rcases h with ⟨eq, flag⟩ | ⟨_, flag⟩
  · exact ⟨eq, flag.symm.trans stable⟩
  · simp [stable] at flag

private theorem Change.le (h : Change p s t) : remaining p t.table ≤ remaining p s.table := by
  rcases h with ⟨eq, _⟩ | ⟨lt, _⟩
  · simp [eq]
  · exact Nat.le_of_lt lt

private structure Advance (p : Problem δ) (s t : State δ) : Prop where
  seen : SeenLe s.seen t.seen
  change : Change p s t
  settled : t.grew = false → ∀ k, ¬s.seen.contains k → t.seen.contains k →
    Settled p t.lookup k (row t.table k)

private theorem Advance.refl (p : Problem δ) (s : State δ) : Advance p s s :=
  ⟨.refl _, .inl ⟨rfl,rfl⟩, fun _ _ a b => (a b).elim⟩

private theorem Advance.ext (h : Advance p s t) (stable : t.grew = false) :
    ∀ k xs, s.lookup k = some xs → t.lookup k = some xs := by
  intro k xs a
  unfold State.lookup at a ⊢
  split at a
  · rename_i known
    rwa [if_pos (h.seen _ known), (h.change.same stable).1]
  · contradiction

private theorem Advance.trans (a : Advance p s t) (b : Advance p t u) : Advance p s u := by
  refine ⟨a.seen.trans b.seen, a.change.trans b.change, ?_⟩
  intro stable k new present
  by_cases ht : t.seen.contains k
  · obtain ⟨eq, before⟩ := b.change.same stable
    obtain ⟨ys, out, kept⟩ := a.settled before k new ht
    exact ⟨ys, Query.eval_mono (b.ext stable) _ out, eq.symm ▸ kept⟩
  · exact b.settled stable k ht present

/-- An unchanged pass answers each request exactly as the final table
    would, even when a request revisits an open ancestor. -/
private structure Answer (p : Problem δ) (s : State δ) (q : Query δ α) where
  out : α
  last : State δ
  advance : Advance p s last
  exact : last.grew = false → q.eval last.lookup = some out

private abbrev Visitor (p : Problem δ) (allowed : State δ → Prop) :=
  (s : State δ) → allowed s → (k : κ) → Answer p s (.request k)

private def act {allowed : State δ → Prop} (visit : Visitor p allowed)
    (extend : ∀ {s t : State δ}, allowed s → SeenLe s.seen t.seen → allowed t)
    (s : State δ) (hs : allowed s) :
    (q : Query δ α) → Answer p s q
  | .done x => ⟨x, s, .refl .., fun _ => rfl⟩
  | .read k next =>
    let x := visit s hs k
    let y := act visit extend x.last (extend hs x.advance.seen) (next x.out)
    ⟨y.out, y.last, x.advance.trans y.advance, fun stable => by
      have prev := (y.advance.change.same stable).2
      have hx := x.exact prev
      rw [Query.eval_request] at hx
      simpa [Query.eval, y.advance.ext stable k x.out hx] using y.exact stable⟩

@[inline] private def remember (p : Problem δ) (s : State δ) (k : κ)
    (a : Answer p (s.enter k) (p.expand k)) : Answer p s (.request k) :=
  let old := row a.last.table k
  let next := merge (p.endpoint k) old a.out
  have all_ := (SeenLe.insert s.seen k).trans a.advance.seen
  if same : next.length = old.length then
    have visited : a.last.seen.contains k := a.advance.seen k (by simp [State.enter])
    ⟨old, a.last, ⟨all_, a.advance.change, fun stable i new seen => by
      by_cases hit : k = i
      · subst i
        exact ⟨a.out, a.exact stable, (no_new_iff ..).mp same⟩
      · exact a.advance.settled stable i (by simpa [State.enter,HashSet.contains_insert,hit] using new) seen⟩,
      fun _ => by simp [State.lookup, visited, old]⟩
  else
    let table := a.last.table.insert k next
    have lt : remaining p table < remaining p s.table :=
      Nat.lt_of_lt_of_le (inserts p _ k a.out same) a.advance.change.le
    ⟨next, {a.last with table, grew := true},
      ⟨all_, .inr ⟨lt, rfl⟩, fun h => by cases h⟩, fun h => by cases h⟩

private def visit (p : Problem δ) (s : State δ) (k : κ) : Answer p s (.request k) :=
  if seen : s.seen.contains k then
    ⟨row s.table k, s, .refl .., fun _ => by simp [State.lookup,seen]⟩
  else
    let child : Visitor p (fun t => SeenLe (s.seen.insert k) t.seen) := fun t _ key => visit p t key
    remember p s k (act child (fun h next => h.trans next) (s.enter k) (.refl _) (p.expand k))
termination_by unvisited p s.seen
decreasing_by exact opens p seen (by assumption)

/-- On failure the root belongs to a closed partial chart lacking the
    requested endpoint. This is the induction premise for completeness. -/
def Excludes (p : Problem δ) (k : κ) (stop : Nat) :=
  ∃ lookup xs, lookup k = some xs ∧ Closed p lookup ∧ ∀ x ∈ xs, p.endpoint k x ≠ stop

private theorem pass_closed (a : Advance p ({table} : State δ) last) (stable : last.grew = false) :
    Closed p last.lookup := by
  intro k xs h
  unfold State.lookup at h
  split at h
  · rename_i seen
    cases Option.some.inj h
    exact a.settled stable k (by simp) seen
  · contradiction

private theorem restart (a : Advance p ({table} : State δ) last) (changed : last.grew = true) :
    remaining p last.table < remaining p table := by
  rcases a.change with ⟨_, same⟩ | ⟨lt, _⟩
  · simp [changed] at same
  · exact lt

private def Outcome (p : Problem δ) (k : κ) (stop : Nat) : Option (δ k) → Prop
  | some x => p.endpoint k x = stop
  | none => Excludes p k stop

private def saturate (p : Problem δ) (k : κ) (stop : Nat) (table : Table δ) :
    { result // Outcome p k stop result } :=
  let ans := visit p {table} k
  match hit : ans.out.find? (fun x => p.endpoint k x == stop) with
  | some x => ⟨some x, by simpa [Outcome] using List.find?_some hit⟩
  | none =>
    if next : ans.last.grew then saturate p k stop ans.last.table
    else
      have stable := Bool.eq_false_iff.mpr next
      ⟨none, ans.last.lookup, ans.out, by simpa using ans.exact stable,
        pass_closed ans.advance stable, by simpa using List.find?_eq_none.mp hit⟩
termination_by remaining p table
decreasing_by exact restart ans.advance next

def solve (p : Problem δ) (k : κ) (stop : Nat) : Option (δ k) := (saturate p k stop {}).val

theorem endpoint (h : solve p k stop = some x) : p.endpoint k x = stop := by
  have valid := (saturate p k stop {}).property
  rw [show (saturate p k stop {}).val = some x from h] at valid
  exact valid

theorem excludes (h : solve p k stop = none) : Excludes p k stop := by
  have valid := (saturate p k stop {}).property
  rw [show (saturate p k stop {}).val = none from h] at valid
  exact valid

end ViveProofs.Grammar.Chart
