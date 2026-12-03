-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! A grammar production reads the current answers at other sites before
returning its own candidates. Each query is finite, even when a production
requests itself. The recursive lookup of those sites belongs to the chart. -/
namespace ViveProofs.Grammar.Chart

variable {κ : Type} {δ : κ → Type} {α β : Type}

abbrev Replies (δ : κ → Type) := (k : κ) → Option (List (δ k))

inductive Query (δ : κ → Type) (α : Type) where
  | done (value : α)
  | read (key : κ) (next : List (δ key) → Query δ α)

namespace Query

def request (k : κ) : Query δ (List (δ k)) := .read k .done

def bind : Query δ α → (α → Query δ β) → Query δ β
  | .done x, f => f x
  | .read k next, f => .read k fun xs => (next xs).bind f

instance : Monad (Query δ) where
  pure := .done
  bind := bind

/-- Results against a fixed partial chart. A missing request interrupts
    evaluation. An empty response is a known site with no candidate. -/
def eval (lookup : Replies δ) : Query δ α → Option α
  | .done x => some x
  | .read k next => (lookup k).bind fun xs => (next xs).eval lookup

@[simp] theorem eval_done (lookup : Replies δ) (x : α) : eval lookup (.done x) = some x := rfl
@[simp] theorem eval_pure (lookup : Replies δ) (x : α) : eval lookup (pure x) = some x := rfl
@[simp] theorem eval_request (lookup : Replies δ) (k : κ) : eval lookup (request k) = lookup k := by
  simp [request, eval]

@[simp] theorem eval_bind (lookup : Replies δ) (q : Query δ α) (f : α → Query δ β) :
    eval lookup (q >>= f) = (eval lookup q).bind (fun x => eval lookup (f x)) := by
  change eval lookup (bind q f) = _
  induction q with
  | done => rfl
  | read k _ ih => cases h : lookup k <;> simp [bind, eval, h, ih]

/-- Adding unrelated sites preserves every query that already has a value. -/
theorem eval_mono {s t : Replies δ} (ext : ∀ k xs, s k = some xs → t k = some xs)
    (q : Query δ α) (found : q.eval s = some value) : q.eval t = some value := by
  induction q with
  | done => exact found
  | read k _ ih =>
    obtain ⟨xs, got, rest⟩ := Option.bind_eq_some.mp found
    simpa [eval, ext k xs got] using ih xs rest

end Query

/-- A chart keeps one witness per endpoint at a requested site. Its finite
    universes are used only in proofs of termination. -/
structure Problem (δ : κ → Type) where
  endpoint : (key : κ) → δ key → Nat
  expand : (key : κ) → Query δ (List (δ key))
  finiteKeys : ∃ keys : List κ, ∀ key, key ∈ keys
  finiteStops : ∃ stops : List Nat, ∀ k x, endpoint k x ∈ stops

def Covers (endpoint : α → Nat) (xs ys : List α) : Prop :=
  ∀ x ∈ xs, ∃ y ∈ ys, endpoint y = endpoint x

/-- Closed means that re-evaluating any requested site in this chart
    succeeds and adds no endpoints. The witnesses themselves may differ. -/
def Settled (p : Problem δ) (lookup : Replies δ) (k : κ) (xs : List (δ k)) : Prop :=
  ∃ ys, (p.expand k).eval lookup = some ys ∧ Covers (p.endpoint k) ys xs

def Closed (p : Problem δ) (lookup : Replies δ) : Prop :=
  ∀ k xs, lookup k = some xs → Settled p lookup k xs

end ViveProofs.Grammar.Chart
