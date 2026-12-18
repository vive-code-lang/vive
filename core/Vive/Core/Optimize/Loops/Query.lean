-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

namespace Vive.Core.Loops

/-- One step of a loop analysis. An input suspends its consumer until the
    dependency has an answer. All steps share the current analysis state. -/
inductive Query (σ α : Type) where
  | answer (x : Option α) (state : σ)
  | input (v : SSA.Value) (resume : Option α → σ → Query σ α) (state : σ)

namespace Query

abbrev Lookup (σ α : Type) := SSA.Value → σ → Query σ α

/-- A request passes its intermediate result and current state to the continuation. -/
def Ask (σ α : Type) (β : Type := Option α) := (β → σ → Query σ α) → σ → Query σ α

@[inline] instance : Monad (@Ask σ α) where
  pure x next := next x
  bind act f next := act fun x => f x next

@[inline] def read (v : SSA.Value) : Ask σ α := .input v

/-- Load operands have no SSA definition to project. A literal can
    enter the analysis domain without suspending its consumer. -/
@[inline] def word (literal : UInt64 → α) : SSA.Word → Ask σ α
  | .literal n => pure (some (literal n))
  | .use v => read v
  | .load _ => pure none

@[inline] def binary (literal : UInt64 → α) (a b : SSA.Word)
    (combine : α → α → Option α) : Ask σ α := do
  -- Check for an unnamed operand before entering the other dependency.
  if b matches .load _ then return none
  let some x ← word literal a | return none
  let some y ← word literal b | return none
  return combine x y

@[inline] def perform (act : StateM σ β) : Ask σ α β := fun next s =>
  let (x,s) := act s
  next x s

abbrev Cache (κ α : Type) [BEq κ] [Hashable κ] := Std.HashMap κ (Option α)

@[inline] def save [BEq κ] [Hashable κ] (key : κ) (x : Option α) (s : Cache κ α) : Cache κ α :=
  if x.isSome then s.modify key fun _ => x else s

/-- Seed an unknown to cut dependency cycles. The continuation records
    the completed answer under the same key, including after suspension. -/
def memo [BEq κ] [Hashable κ] (key : κ) (job : Ask (Cache κ α) α) (s : Cache κ α) :
    Query (Cache κ α) α :=
  let (prior,s) := s.getThenInsertIfNew? key none
  match prior with
  | some x => .answer x s
  | none => job (fun x s => .answer x (save key x s)) s

-- Thread the state through each suspended consumer and keep both
-- dependency descent and resumption in tail position.
@[specialize inspect strict] private partial def solve [Inhabited σ]
    (inspect : Lookup σ α) (strict : Bool) (job : Query σ α)
    (stack : List (Option α → σ → Query σ α)) : Option α × σ :=
  match job,stack with
  | .answer x s,[] => (x,s)
  | .answer x s,next::rest =>
    if strict && x.isNone then (none,s) else solve inspect strict (next x s) rest
  | .input v next s,stack =>
    match inspect v s with
    | .answer x t =>
      if strict && x.isNone then (none,t) else solve inspect strict (next x t) stack
    | more => solve inspect strict more (next::stack)

@[inline] def run [Inhabited σ] (inspect : Lookup σ α) (job : Ask σ α) : StateM σ (Option α) :=
  fun s => solve inspect true (job .answer s) []

/-- A missing dependency aborts a strict walk. Selects and paired reads
    can still use their other operand. -/
@[inline] def value [Inhabited σ] (inspect : Lookup σ α) (v : SSA.Value)
    (strict := true) : StateM σ (Option α) := fun s => solve inspect strict (inspect v s) []

end Query
end Vive.Core.Loops
