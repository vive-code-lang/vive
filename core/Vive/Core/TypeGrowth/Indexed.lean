-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth
import Vive.ControlFlow.Components

/-! Expose the three indexed loops in the specialization checker.
    The final scan separates both ends of every growing constraint. -/
namespace Vive.Core.TypeGrowth

abbrev IDs := Std.HashMap Vertex Nat
abbrev Network := Vive.ControlFlow.Forest.Graph

def intern (ids : IDs) (v : Vertex) := if ids.contains v then ids else ids.insert v ids.size
def endpoints (ids : IDs) (e : Edge) := intern (intern ids e.src) e.dst
def index (es : List Edge) := es.foldl endpoints {}

def connect (ids : IDs) (graph : Network) (e : Edge) := graph.modify ids[e.src]! (ids[e.dst]! :: ·)
def graph (ids : IDs) (es : List Edge) := es.foldl (connect ids) (Array.replicate ids.size [])

def record (xs : Array Nat) (item : List Nat × Nat) := item.1.foldl (fun out v => out.set! v item.2) xs
def labels (n : Nat) (trees : List (List Nat)) := trees.zipIdx.foldl record (Array.replicate n 0)

def groups (es : List Edge) := (Vive.ControlFlow.components? (graph (index es) es)).get!
def colors (es : List Edge) := labels (index es).size (groups es)

def bad (ids : IDs) (out : Array Nat) (e : Edge) := e.grows && out[ids[e.src]!]! == out[ids[e.dst]!]!

private theorem loop {f : α → σ → Result (ForInStep σ)} {xs : List α}
    (op : σ → α → σ) (step : ∀ x s, f x s = .ok (.yield (op s x))) :
    forIn xs initial f = .ok (xs.foldl op initial) := by
  induction xs generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,step,List.foldl_cons]
    exact ih

private theorem stage {f : α → σ → Result (ForInStep σ)} {xs : List α} {next : σ → Result Unit}
    (op : σ → α → σ) (step : ∀ x s, f x s = .ok (.yield (op s x)))
    (rest : next (xs.foldl op seed) = result) :
    (forIn xs seed f >>= next) = result := by rw [loop op step]; exact rest

private theorem group {f : α → σ → Result (ForInStep σ)} {xs : List α}
    (op : σ → α → σ) (step : ∀ x s, f x s = .ok (.yield (op s x))) :
    (do let r ← forIn xs seed f; pure (ForInStep.yield r)) = .ok (.yield (xs.foldl op seed)) := by
  rw [loop op step]
  rfl

def why (e : Edge) := s!"unbounded type specialization: {e.src.1}.{e.src.2} grows through {e.dst.1}.{e.dst.2}"

private def guardEdge (ids : IDs) (out : Array Nat) (e : Edge) (_ : Unit) : Result (ForInStep Unit) :=
  if bad ids out e then .error (why e) else .ok (.yield ())

def verdict (selected : Option Edge) : Result Unit := selected.elim (.ok ()) (fun e => .error (why e))

private theorem final (es : List Edge) (ids : IDs) (out : Array Nat) :
    (do let _ ← forIn es () (guardEdge ids out); pure ()) = verdict (es.find? (bad ids out)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.forIn_cons]
    cases h : bad ids out e <;> simp [guardEdge,h,List.find?_cons,bind,Except.bind,verdict] at ih ⊢
    exact ih

def first? (es : List Edge) := es.find? (bad (index es) (colors es))

theorem check_eq (es : List Edge) : check es = verdict (first? es) := by
  by_cases any_ : es.any Edge.grows
  · simp only [check,any_,↓reduceIte,pure_bind]
    apply stage endpoints
    · intro e ids
      change (do let out ← forIn [e.src,e.dst] ids _; pure (ForInStep.yield out)) = _
      apply group intern
      intro v table
      cases h : table.contains v <;> simp [intern,h,pure,Except.pure]
    apply stage (connect (index es))
    · intros; rfl
    apply stage record
    · intro ⟨g,n⟩ labels_
      apply group (fun (ys : Array Nat) v => ys.set! v n)
      intros; rfl
    exact final es (index es) (colors es)
  · have no : first? es = none := by
      apply List.find?_eq_none.mpr
      intro e mem
      have flag : e.grows = false := by
        cases ok : e.grows <;> try rfl
        exact (any_ (List.any_eq_true.mpr ⟨e,mem,ok⟩)).elim
      simp [bad,flag]
    simp [check,any_,no,verdict,pure,Except.pure]

theorem indexed (es : List Edge) : check es = .ok () ↔ ∀ e ∈ es, bad (index es) (colors es) e = false := by
  rw [check_eq]
  have result (o : Option Edge) : verdict o = .ok () ↔ o = none := by cases o <;> simp [verdict]
  simp [result,first?,List.find?_eq_none]

theorem error_iff : check es = .error msg ↔ ∃ e, first? es = some e ∧ why e = msg := by
  rw [check_eq]
  cases first? es <;> simp [verdict]

end Vive.Core.TypeGrowth
