-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Step
import Vive.Compiler.Optimization.Banks.Launch

/-! Advance a pair of active workers. The number of steps is
fixed across a fork and can absorb one fused pair otherwise. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {c d : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
variable {args : List Nat} {ok : Bool} {cut : Standard.Cut} {kept : Standard.Local}
variable {u : Slots} {l r : Rows} {tail : Bool}

def Moves (env : Methods) (base : Option String) (p q : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (i j : Nat) (x y : Process) :=
  let first := tick p cfg policy i x
  let target := tick q cfg policy j y
  Couple env policy base first target ∨ (env.fixed = false ∧ Couple env policy base (tick p cfg policy (i+1) first) target)

theorem Chain.go (path : Chain env policy base inner a b) (linked : Linked p q env)
    (live : Match env policy a.proc b.proc pc full s ls rs) :
    Moves env base p q cfg policy i j (state a pc s held ls w) (state b pc s held rs w) := by
  obtain ⟨src,dst,before,after,step|call|fork,post⟩ := accepted (path.code.all _ _ live.seen)
  · by_cases ret : ∃ ok, src = .ret ok
    · obtain ⟨_,rfl⟩ := ret
      cases step
      left
      exact path.returning live before after post
    rcases action (i := i) (j := j) before after step (fun _ h => ret ⟨_,h⟩) live with one|two
    · left; exact path.matching one
    · right; exact ⟨two.1,path.matching two.2⟩
  · left; exact path.entering linked live before after call
  · left; exact path.launch linked live before after fork

end Vive.Compiler.Optimization.Banks
