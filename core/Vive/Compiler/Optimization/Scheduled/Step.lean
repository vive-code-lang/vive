-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Allocation
import Vive.Compiler.Optimization.Scheduled.Bank
import Vive.Compiler.Optimization.Scheduled.Call
import Vive.Compiler.Optimization.Scheduled.Ordinary

/-! The paired execution advances one instruction at a time
through the graph, including omitted writes and bank effects. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (Context state tick Rows keys)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}
variable {i pc y n d : Nat} {s t : Slots} {ls rs : Rows} {held : Standard.Local} {w : Scheduler.World}

theorem advance (links : Linked p q names) (path : Chain p policy names a b) (live : Live p policy a.proc b.proc pc s t ls rs) :
    Moves p q names cfg policy i a b pc s t held ls rs w := by
  obtain ⟨_,_,one,two,rule⟩ := path.code.sites pc live.here
  cases rule with
  | action local_ left right => exact ordinary path live one two left right local_
  | allocate ok data => exact allocation path live one two ok data
  | grant ok =>
    unfold Resource at ok
    split at ok
    · exact returning path live one two ok
    · exact choice path live one two ok
    · exact sweep path live one two ok
    · obtain ⟨dst,src,visible,next⟩ := ok
      exact copy path live one two dst src visible next
    · obtain ⟨found,visible,marks,cut,tail⟩ := ok
      exact calling path live links one two found visible marks cut tail
    · contradiction

theorem Paired.tick (links : Linked p q names) (pair : Paired p policy names x z) :
    Paired p policy names (Banks.tick p cfg policy i x) (Banks.tick q cfg policy i z) := by
  cases pair with
  | done eq => exact .done eq
  | error => exact .error
  | next path live => exact advance links path live

theorem Paired.walk (links : Linked p q names) (pair : Paired p policy names x z) (fuel : Nat) :
    Paired p policy names (Banks.walk p cfg policy i fuel x) (Banks.walk q cfg policy i fuel z) := by
  induction fuel generalizing i x z with
  | zero => simpa using pair
  | succ n ih =>
    rw [Banks.walk_succ,Banks.walk_succ]
    exact ih (pair.tick links)

end Vive.Compiler.Optimization.Scheduled
