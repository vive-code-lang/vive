-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Allocation
import Vive.Compiler.Optimization.Scheduled.Bank
import Vive.Compiler.Optimization.Scheduled.Saved
import Vive.Compiler.Optimization.Scheduled.Protocol
import Vive.Compiler.Optimization.Scheduled.Call
import Vive.Compiler.Optimization.Scheduled.Ordinary

/-! The paired execution advances one instruction at a time
through the graph, including omitted writes and bank effects. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (Context state tick Rows keys)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}
variable {i pc y n d : Nat} {s t : Slots} {ls rs : Rows} {held : Standard.Local} {w : Scheduler.World}

theorem basic (links : Linked p q names) (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (provided : Support p policy names (state a pc s held ls w))
    (one : a.proc.code[pc]? = some before) (two : b.proc.code[pc]? = some after)
    (rule : Rule names a.proc b.proc pc (positions p a.proc b.proc) (validated p names a.proc pc) before after) :
    Moves p q names total cfg policy i a b pc s t held ls rs w := by
  have facts : Holds (validated p names a.proc pc) s := provided.holds live.past.holds
  cases rule with
  | action local_ left right => exact ordinary path live one two left right local_ facts
  | allocate l r ok data => exact allocation path live one two l r ok data facts
  | grant ok =>
    unfold Resource at ok
    split at ok
    · exact returning path live one two ok
    · exact choice path live one two ok
    · exact protocol path live one two ok.1 ok.2.1 ok.2.2
    · exact sweep path live one two ok
    · exact save path live one two ok.1 ok.2.1 ok.2.2
    · exact restore path live one two ok.1 ok.2.1 ok.2.2
    · obtain ⟨dst,src,visible,next⟩ := ok
      exact copy path live one two dst src visible next
    · obtain ⟨found,visible,marks,cut,tail⟩ := ok
      exact calling path live links one two found visible marks cut tail
    · contradiction

theorem Paired.tick (exact_ : names.replay = false) (links : Linked p q names) (pair : Paired p policy names total x z) (provided : Support p policy names x) :
    Paired p policy names total (Banks.tick p cfg policy i x) (Banks.tick q cfg policy i z) := by
  cases pair with
  | done eq => exact .done eq
  | error => exact .error
  | next path live =>
    obtain ⟨_,_,one,two,rule|other⟩ := path.code.sites _ live.here
    · exact basic links path live provided one two rule
    · cases exact_.symm.trans other.1

theorem Paired.walk (exact_ : names.replay = false) (links : Linked p q names) (pair : Paired p policy names total x z) (provided : Support p policy names x) (fuel : Nat) :
    Paired p policy names total (Banks.walk p cfg policy i fuel x) (Banks.walk q cfg policy i fuel z) := by
  induction fuel generalizing i x z with
  | zero => simpa using pair
  | succ n ih =>
    rw [Banks.walk_succ,Banks.walk_succ]
    exact ih (pair.tick exact_ links provided) provided.tick

end Vive.Compiler.Optimization.Scheduled
