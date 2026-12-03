-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Chart.Grammar

/-! In a closed chart, induction on a grammar derivation finds its
endpoint among the candidates. At concatenation, the left candidate
may be ambiguous. Only its endpoint determines the next request. -/
namespace ViveProofs.Grammar.Chart

variable {α : Type} {c : Input α} {lookup : Replies (@At _ c)}

private theorem follow_keeps {cont : ∀ j, Plan c b j}
    {join : (x : Span c a i) → Span c b x.stop → Span c r i}
    (h : (follow cont join acc xs).eval lookup = some out) : acc ⊆ out := by
  induction xs generalizing acc with
  | nil =>
    have := Option.some.inj h
    subst out
    exact List.Subset.refl _
  | cons x xs ih =>
    simp only [follow, Query.eval_bind] at h
    obtain ⟨ys, _, rest⟩ := Option.bind_eq_some.mp h
    exact fun _ m => ih rest (List.mem_append_right _ m)

private theorem followed {cont : ∀ j, Plan c b j}
    {join : (x : Span c a i) → Span c b x.stop → Span c r i}
    (h : (follow cont join acc xs).eval lookup = some out) (member : x ∈ xs) :
    ∃ ys, (cont x.stop).eval lookup = some ys ∧ ∀ y ∈ ys, join x y ∈ out := by
  induction xs generalizing acc with
  | nil => contradiction
  | cons z xs ih =>
    simp only [follow, Query.eval_bind] at h
    obtain ⟨ys, found, rest⟩ := Option.bind_eq_some.mp h
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨ys, found, fun y m => follow_keeps rest
        (List.mem_append_left _ (List.mem_map.mpr ⟨y,m,rfl⟩))⟩
    · exact ih rest later

private theorem ref_expand (found : c.rules.lookup n = some r) (h : Form c (.ref n)) (i : Pos c) :
    expand c (.ref n) h i = (do
      let xs ← query c r (.body found) i
      return xs.map (Span.ref found)) := by
  have hit := (c.lookup n).trans found
  simp only [expand]
  split <;> rename_i got
  · simp [hit] at got
  · cases Option.some.inj (got.symm.trans hit)
    rfl

private theorem Covers.keep {xs ys : List (Span c r i)}
    (h : Covers (fun x => x.stop.val) xs ys) (stop : HasEnd xs n) : HasEnd ys n := by
  obtain ⟨x, m, eq⟩ := stop
  obtain ⟨y, mem, same⟩ := h x m
  exact ⟨y, mem, same.trans eq⟩

private theorem covers_request {h : Form c r} {i : Pos c} {xs : List (Span c r i)} (closed : Closed (problem c) lookup)
    (got : (ask h i).eval lookup = some xs) :
    ∃ ys, (expand c r h i).eval lookup = some ys ∧ Covers (fun x => x.stop.val) ys xs := by
  exact closed ⟨r, i, h⟩ xs (by simpa [ask] using got)

private theorem of_derivation (closed : Closed (problem c) lookup)
    (d : Derives c.rules c.vocab r words) {h : Form c r} {i : Pos c} {xs : List (Span c r i)}
    (p : Path c.steps i.val words stop) (got : (query c r h i).eval lookup = some xs) :
    HasEnd xs stop := by
  induction d generalizing i stop with
  | literal ok =>
    cases Option.some.inj got
    exact literal_hit p ok
  | token ok =>
    cases Option.some.inj got
    exact token_hit p ok
  | ref found _ ih =>
    obtain ⟨_, ran, keep⟩ := covers_request closed got
    apply keep.keep
    simp only [ref_expand found, Query.eval_bind, Query.eval_pure] at ran
    obtain ⟨_, lhs, result⟩ := Option.bind_eq_some.mp ran
    cases Option.some.inj result
    obtain ⟨x, m, hit⟩ := ih p lhs
    exact ⟨Span.ref found x, List.mem_map.mpr ⟨x,m,rfl⟩, hit⟩
  | seq _ _ left right =>
    obtain ⟨j, before, after⟩ := p.split
    simp only [query, Query.eval_bind] at got
    obtain ⟨_, l, rest⟩ := Option.bind_eq_some.mp got
    obtain ⟨x, mx, rfl⟩ := left before l
    obtain ⟨_, r, incl⟩ := followed rest mx
    obtain ⟨y, my, hit⟩ := right after r
    exact ⟨Span.seq x y, incl y my, hit⟩
  | left _ ih =>
    simp only [query, Query.eval_bind, Query.eval_pure] at got
    obtain ⟨_, l, rest⟩ := Option.bind_eq_some.mp got
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some.mp rest
    cases Option.some.inj eq
    obtain ⟨x, m, hit⟩ := ih p l
    exact ⟨Span.left x, List.mem_append_left _ (List.mem_map.mpr ⟨x,m,rfl⟩), hit⟩
  | right _ ih =>
    simp only [query, Query.eval_bind, Query.eval_pure] at got
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some.mp got
    obtain ⟨_, r, eq⟩ := Option.bind_eq_some.mp rest
    cases Option.some.inj eq
    obtain ⟨x, m, hit⟩ := ih p r
    exact ⟨Span.right x, List.mem_append_right _ (List.mem_map.mpr ⟨x,m,rfl⟩), hit⟩
  | absent =>
    simp only [query, Query.eval_bind, Query.eval_pure] at got
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some.mp got
    cases Option.some.inj eq
    exact ⟨Span.absent i, List.mem_cons_self, p.empty⟩
  | present _ ih =>
    simp only [query, Query.eval_bind, Query.eval_pure] at got
    obtain ⟨_, before, eq⟩ := Option.bind_eq_some.mp got
    cases Option.some.inj eq
    obtain ⟨x, m, hit⟩ := ih p before
    exact ⟨Span.present x, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,m,rfl⟩), hit⟩
  | nil =>
    obtain ⟨_, ran, keep⟩ := covers_request closed got
    apply keep.keep
    simp only [expand, Query.eval_bind] at ran
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some.mp ran
    exact ⟨Span.nil i, follow_keeps rest List.mem_cons_self, p.empty⟩
  | more _ _ left right =>
    obtain ⟨_, ran, keep⟩ := covers_request closed got
    apply keep.keep
    obtain ⟨j, before, after⟩ := p.split
    simp only [expand, Query.eval_bind] at ran
    obtain ⟨_, l, rest⟩ := Option.bind_eq_some.mp ran
    obtain ⟨x, mx, rfl⟩ := left before l
    obtain ⟨_, r, incl⟩ := followed rest mx
    obtain ⟨y, my, hit⟩ := right after r
    exact ⟨Span.more x y, incl y my, hit⟩

theorem Closed.complete (closed : Closed (problem c) lookup) {k : Site c} {xs : List (At k)}
    (found : lookup k = some xs) (d : Derives c.rules c.vocab k.term words)
    (p : Path c.steps k.pos.val words stop) : HasEnd xs stop := by
  rcases k with ⟨r, i, h⟩
  obtain ⟨_, ran, keep⟩ := closed _ _ found
  cases r with
  | ref n | many n => exact of_derivation closed d (h := h) p (by simpa [query,ask] using found)
  | literal _ | token _ | seq _ _ | alt _ _ | optional _ =>
    exact Covers.keep keep (of_derivation closed d (h := h) p ran)

end ViveProofs.Grammar.Chart
