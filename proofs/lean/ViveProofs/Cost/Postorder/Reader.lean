-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder.Refusal

/-! Count work and pending state in the production postorder traversal, including a refused child lookup. -/
namespace ViveProofs.Cost.Postorder

open Vive.Analysis.Postorder

variable {α : Type}

abbrev Lookup (α : Type) := α → Except String (List α)
abbrev Stack (α : Type) := List (α × List α)
abbrev Outcome (α : Type) := Except String (List α × Bool)

/-- Count the unexamined vertices, including sibling lists stored
    while the reader completes a deeper subtree. -/
def waiting (xs : List α) (stack : Stack α) := xs.length + (stack.flatMap Prod.snd).length

structure Work (α : Type) where
  reads : List α := []
  pops : Nat := 0
  emits : Nat := 0
  depth : Nat := 0
  pending : Nat := 0

def Work.pop (w : Work α) (todo : List α) (stack : Stack α) (get : Option α) : Work α :=
  ⟨get.toList ++ w.reads, w.pops+1, w.emits, max stack.length w.depth, max (waiting todo stack) w.pending⟩

def Work.emit (w : Work α) (stack : Stack α) : Work α :=
  ⟨w.reads, w.pops, w.emits+1, max stack.length w.depth, max (waiting [] stack) w.pending⟩

variable [BEq α] [Hashable α]

/-- A trace of the explicit pending list, suspended frames, finished
    and active sets, and output array in the executable reader. -/
inductive Run (next : Lookup α) : List α → Stack α → Std.HashSet α → Std.HashSet α → Array α → Bool → Outcome α → Work α → Prop
  | finish : Run next [] [] f a result c (.ok (result.toList,c)) {}
  | emit (tail : Run next todo st (f.insert x) (a.erase x) (result.push x) c out w) :
      Run next [] ((x,todo)::st) f a result c out (w.emit ((x,todo)::st))
  | reuse (old : f.contains x) (tail : Run next todo st f a result c out w) :
      Run next (x::todo) st f a result c out (w.pop (x::todo) st none)
  | cycle (fresh : ¬f.contains x) (loop_ : a.contains x) (tail : Run next todo st f a result true out w) :
      Run next (x::todo) st f a result c out (w.pop (x::todo) st none)
  | open_ (fresh : ¬f.contains x) (free : ¬a.contains x) (get : next x = .ok children)
      (tail : Run next children ((x,todo)::st) f (a.insert x) result c out w) :
      Run next (x::todo) st f a result c out (w.pop (x::todo) st (some x))
  | fail (fresh : ¬f.contains x) (free : ¬a.contains x) (get : next x = .error why) :
      Run next (x::todo) st f a result c (.error why) (Work.pop {} (x::todo) st (some x))

variable {next : Lookup α}

theorem Run.read (ok : Run next todo st f a result c out w) :
    walk next todo st f a result c = some out := by
  induction ok with
  | finish => rw [walk]
  | emit _ ih => rw [walk]; exact ih
  | reuse seen _ ih => rw [walk,if_pos seen]; exact ih
  | cycle no seen _ ih => rw [walk,if_neg no,if_pos seen]; exact ih
  | open_ no ok h _ ih => rw [walk,if_neg no,if_neg ok,h]; exact ih
  | fail no ok h => rw [walk,if_neg no,if_neg ok,h]

theorem counted (ok : walk next todo st f a result c = some out) :
    ∃ w, Run next todo st f a result c out w := by
  apply walk.partial_correctness next (fun todo st f a result c out => ∃ w, Run next todo st f a result c out w)
    ?_ _ _ _ _ _ _ _ ok
  intro more ih todo st f a result c out ran
  cases todo with
  | nil =>
    cases st
    · cases ran; exact ⟨_,.finish⟩
    rename_i pair _
    cases pair
    obtain ⟨_,tail_⟩ := ih _ _ _ _ _ _ _ ran
    exact ⟨_,.emit tail_⟩
  | cons x todo =>
    dsimp only at ran
    split at ran
    · obtain ⟨_,tail_⟩ := ih _ _ _ _ _ _ _ ran
      exact ⟨_,.reuse (by assumption) tail_⟩
    split at ran
    · obtain ⟨_,tail_⟩ := ih _ _ _ _ _ _ _ ran
      exact ⟨_,.cycle (by assumption) (by assumption) tail_⟩
    split at ran
    · obtain ⟨_,tail_⟩ := ih _ _ _ _ _ _ _ ran
      exact ⟨_,.open_ (by assumption) (by assumption) (by assumption) tail_⟩
    cases ran
    exact ⟨_,.fail (by assumption) (by assumption) (by assumption)⟩

abbrev Read (roots : List α) (next : Lookup α) := Run next roots [] {} {} #[] false

theorem Read.result (h : Read roots next out w) : ofRoots roots next = out := by
  rw [ofRoots,h.read]; rfl

end ViveProofs.Cost.Postorder
