-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.History
import Vive.Compiler.Correspondence.Sources

namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame Frame.Order

/-- Locate a loop in the typed command schedule, before symbol relocation
    or SSA. The original binder token remains in the script. -/
def resolve (s : Script) (loop : Surface.Frame.CountLoop) : Result Range := do
  let operands := Check.OperandScope.ofProc (ValueInputs.bodyScope s.frame)
  let label := fun n => (s.frame.labels.lookup n).elim (throw s!"unknown loop label '{n}'") pure
  let item ← loop.item.mapM fun
    | .index dst => do return Surface.Frame.RangeItem.index (← operands.index dst)
    | .byte dst src => do return .byte (← operands.index dst) (← operands.index src)
    | .word dst src => do return .word (← operands.index dst) (← operands.index src)
  return ⟨← operands.word loop.first, ← operands.index loop.limit, ← operands.index loop.index,
    ← label loop.test, ← label loop.body, ← label loop.advance, ← label loop.stop,item⟩

def CheckedRange (s : Order.Program) (width : Nat) (loop : Surface.Frame.CountLoop) : Prop :=
  ∃ r, resolve s.script loop = .ok r ∧ Valid r s width

private def all (s : Order.Program) (width : Nat) :
    (xs : List Surface.Frame.CountLoop) → Result (PLift (∀ loop ∈ xs, CheckedRange s width loop))
  | [] => .ok ⟨by simp⟩
  | loop::xs => do
    let at_ := fun e => s!"line {loop.binder.line}, column {loop.binder.column}, '{loop.binder.text}': {e}"
    match h : resolve s.script loop with
    | .error e => throw (at_ e)
    | .ok r =>
      let valid ← (certify r s width).mapError at_
      let more ← all s width xs
      return ⟨List.forall_mem_cons.mpr ⟨⟨r,h,valid.down⟩,more.down⟩⟩

def CheckedBody (t : Expansion commands ctx graph q) (count : Nat) : Prop :=
  count = t.script.counts.length ∧ ∀ loop ∈ t.script.counts, CheckedRange t.source q.decl.slots.length loop

/-- Count lexical sites in one selected worker. A supplied Core worker
    has no recorded Surface ranges. The number counts sites irrespective
    of how often their guards execute. -/
def Covered (ctx : Selection.Context) (graph : Checked) (q : CheckedProc)
    (source : Option Correspondence.Authored) (count : Nat) : Prop :=
  match source with
  | none => count = 0
  | some (.framed s) => ∃ t : Frame.Translation s ctx graph q, CheckedBody t.toExpansion count
  | some (.value s) => ∃ t : Values.Translation s ctx graph q, CheckedBody t.checked count

abbrev Summary (ctx : Selection.Context) (graph : Checked) (q : CheckedProc)
    (source : Option Correspondence.Authored) := Result {count : Nat // Covered ctx graph q source count}

def framed (t : Frame.Translation s ctx graph q) : Summary ctx graph q (some (.framed s)) := do
  let proof ← all t.source q.decl.slots.length t.script.counts
  return ⟨t.script.counts.length,t,rfl,proof.down⟩

def brace (t : Values.Translation s ctx graph q) : Summary ctx graph q (some (.value s)) := do
  let proof ← all t.checked.source q.decl.slots.length t.checked.script.counts
  return ⟨t.checked.script.counts.length,t,rfl,proof.down⟩

end Vive.Compiler.Correspondence.Iteration
