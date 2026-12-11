-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceFacts
import Vive.Compiler.Optimization.Differences

/-! A write that always replaces a destination without reading its
previous contents ends that position's period of disagreement. -/

namespace Vive.Compiler.Optimization
open Core Reference

private def excludes (i : Nat) : Arg → Bool
  | .lit _ => true
  | .reg k => i != k

def refreshes? : Op → Option Nat
  | .endLoans [d] | .clear d => some d
  | .set d x | .countZeros _ d x => if excludes d x then some d else none
  | .bin _ d x y => if excludes d x && excludes d y then some d else none
  | .borrow d i _ | .len d i | .capacity d i | .slen d i | .scap d i =>
    if d != i then some d else none
  | _ => none

private theorem again (s : Slots) (i : Nat) (v : Option Value) : (s.set! i none).set! i v = s.set! i v := by
  by_cases h : i < s.size <;> simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]

private theorem word {s : Slots} (skip : excludes i k) : readArg (s.set! i none) k = readArg s k := by
  cases k
  · rfl
  · simp only [excludes,bne_iff_ne] at skip
    simp only [readArg,liveAt_set_other skip]

private theorem reset (h : refreshes? op = some d) :
    runOp policy (s.set! d none) mem op = runOp policy s mem op := by
  unfold refreshes? at h
  split at h <;> try contradiction
  · cases h
    simp only [runOp,List.foldl_cons,List.foldl_nil,again]
  · cases h
    simp only [runOp,again]
  all_goals
    split at h <;> try contradiction
    rename_i ok
    cases h
    first
    | solve | simp only [runOp,word ok,again]
    | solve | obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok; simp only [runOp,word x,word y,again]
    | simp only [bne_iff_ne] at ok
      simp only [runOp,readPlace,readRoot,readLength_congr (liveAt_set_other ok),
        readBuffer,readIndexed,liveAt_set_other ok,again]

def updated (m : Hidden) (op : Op) : Hidden :=
  match refreshes? op with
  | some d => m.reveal d
  | none => m

private theorem uniform (eq : Agree m s t) (safe : Visibility.exposed m.visible op) :
    (runOp policy s mem op).map (Visibility.effect m.visible Hidden.forget) =
      (runOp policy t mem op).map (Visibility.effect m.visible Hidden.forget) := by
  rw [←Visibility.primitive safe,←Visibility.primitive safe]
  exact congrArg (fun slots => runOp policy slots mem op) eq

theorem Agree.operation (eq : Agree m s t) (safe : Visibility.exposed (updated m op).visible op) :
    (runOp policy s mem op).map (Visibility.effect (updated m op).visible Hidden.forget) =
      (runOp policy t mem op).map (Visibility.effect (updated m op).visible Hidden.forget) := by
  cases h : refreshes? op <;> simp only [updated,h] at safe ⊢
  · exact uniform eq safe
  · rename_i d
    simpa only [reset h] using uniform (policy := policy) (mem := mem) (eq.clear d) safe

end Vive.Compiler.Optimization
