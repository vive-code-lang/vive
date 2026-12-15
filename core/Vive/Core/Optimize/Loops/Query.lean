-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Names

namespace Vive.Core.Loops

/-- One step of a loop analysis. An input suspends its consumer until the
    dependency has an answer. All steps share the current analysis state. -/
inductive Query (σ α : Type) where
  | answer (x : Option α)
  | input (v : SSA.Value) (resume : Option α → Query σ α)
  | effect (act : σ → Query σ α × σ)

namespace Query

abbrev Lookup (σ α : Type) := SSA.Value → StateM σ (Query σ α)

def Ask (σ α : Type) (β : Type := Option α) := (β → Query σ α) → Query σ α

@[inline] instance : Monad (@Ask σ α) where
  pure x next := next x
  bind act f next := act fun x => f x next

@[inline] def read (v : SSA.Value) : Ask σ α := .input v

@[inline] def perform (act : StateM σ β) : Ask σ α β :=
  fun next => .effect (next <$> act)

abbrev Cache (κ α : Type) [BEq κ] [Hashable κ] := Std.HashMap κ (Option α)

@[inline] def save [BEq κ] [Hashable κ] (key : κ) (x : Option α) (s : Cache κ α) : Cache κ α :=
  if x.isSome then s.modify key fun _ => x else s

/-- Seed a pending definition with an unknown to break cycles. The walk
    writes suspended answers with the same key used here. -/
@[inline] def memo [BEq κ] [Hashable κ] (key : κ) (job : Ask (Cache κ α) α) :
    StateM (Cache κ α) (Query (Cache κ α) α) := do
  let prior ← modifyGet fun (s : Cache κ α) => s.getThenInsertIfNew? key none
  if let some x := prior then return .answer x
  let q := job .answer
  if let .answer x := q then modify (save key x)
  return q

-- Passing state explicitly keeps recursive calls in tail position even
-- when a long chain resumes with one effect per definition.
@[specialize inspect write strict] private partial def solve [Inhabited σ]
    (inspect : Lookup σ α) (write : SSA.Value → Option α → σ → σ) (strict : Bool)
    (job : Query σ α) (stack : List (SSA.Value × (Option α → Query σ α))) (s : σ) :
    Option α × σ :=
  match job with
  | .answer x => match stack with
    | [] => (x,s)
    | (key,next)::rest =>
      if strict && x.isNone then (none,s)
      else solve inspect write strict (next x) rest (write key x s)
  | .input v next =>
    let (child,t) := inspect v s
    match child with
    | .answer x =>
      if strict && x.isNone then (none,t)
      else solve inspect write strict (next x) stack t
    | more => solve inspect write strict more ((v,next)::stack) t
  | .effect act =>
    let (more,t) := act s
    solve inspect write strict more stack t

/-- In a strict walk a missing input leaves every pending consumer unknown.
    Selects and read pairs can still use the other operand. -/
@[inline] def run [Inhabited σ] (inspect : Lookup σ α)
    (write : SSA.Value → Option α → σ → σ) (job : Query σ α) (strict := true) :
    StateM σ (Option α) :=
  solve inspect write strict job []

end Query
end Vive.Core.Loops
