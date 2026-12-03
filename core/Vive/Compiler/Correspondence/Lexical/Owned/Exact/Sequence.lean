-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Joins
import Vive.Compiler.Correspondence.Marked.Series.Reader

/-!
# A single proof at each shared join

Read the source sequence once. A completed visit either observes
the next public action within the piece or transfers the current
bindings to the following piece. The later proof starts at its own
entry and applies to every path supplying the checked values.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

namespace Joins

def Stage (scope : Scope) (q : CheckedProc) (pc : Nat) (plan : Protocol) :=
  ∀ {slots p policy σ} {oracle : Provider.Oracle σ} {m h trace point n k},
    scope.Includes p → slots.size = q.decl.slots.length → Observes p policy oracle q pc slots m h trace point n k →
    Allows ⟨slots,trace⟩ point plan trace

variable {q : CheckedProc} {scope : Scope}

private theorem Stage.last (check : PhaseCheck scope q pc [] none plan) : Stage scope q pc plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ included width run
  rcases check.passes included width (by simp [EmptyAt]) run with done | ⟨_,no,_⟩
  · exact done
  · contradiction

private theorem Stage.next (aim : ContinuesAt layout target plan) (rest : Stage scope q dest target)
    (part : PhaseCheck scope q pc [] (some (.recurrent dest {})) (cut layout plan)) : Stage scope q pc plan := by
  intro _ _ _ _ _ _ _ _ _ _ _ included width run
  rcases part.passes included width (by simp [EmptyAt]) run with done | ⟨head,hit,move⟩
  · exact final done
  · cases Option.some.inj hit
    obtain ⟨_,_,_,_,_,_,rfl,reached,_,fit,size,_,later⟩ := move
    exact join aim reached fit (rest included size later)

private def prep (sigs : Contracts) (sig : Signature) (ps : List Placement) (parts : List Protocol) :=
  prepare sigs sig ps [] (sequence sig.first parts)

private def pieces (scope : Scope) (q : CheckedProc) (sigs : Contracts) (sig : Signature)
    (ps : List Placement) (pc : Nat) (locations : List Nat) : (parts : List Protocol) →
    Result (PLift (Stage scope q pc (prep sigs sig ps parts)))
  | [] => .error "missing final match"
  | [part] => do
    let check ← checkPhase scope q pc [] none (prep sigs sig ps [part])
    return ⟨Stage.last check.down⟩
  | part :: next :: parts => do
    let dest :: places := locations | throw "missing next match"
    let layout := homes sig.first
    let plan := prep sigs sig ps (part :: next :: parts)
    let checked ← checkPhase scope q pc [] (some (.recurrent dest {})) (cut layout plan)
    let rest ← pieces scope q sigs sig layout dest places (next :: parts)
    return ⟨Stage.next (prepared part _) rest.down checked.down⟩

def validate (scope : Scope) (q : CheckedProc) (sigs : Contracts) (sig : Signature) (target : String) (parts : List Protocol) :
    Result (PLift (Validation q (completeRoles sigs sig [] (sequence sig.first parts)) scope)) := do
  let check ← pieces scope q sigs sig (homes sig.width) 0 (Series.joins q target) parts
  return ⟨⟨by
    intro args _ _ _ _ _ _ _ _ _ _ included count ran
    have width : (entrySlots q args).size = q.decl.slots.length := by simp [entrySlots,Proc.slots,count]
    exact check.down included width ran⟩⟩

end Joins

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
