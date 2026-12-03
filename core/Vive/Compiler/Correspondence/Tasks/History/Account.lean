-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Chain
import Vive.Compiler.Correspondence.Tasks.History.Parent
import Vive.Compiler.Correspondence.Tasks.History.Result

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Prefix (Demand Values Plan Provided ranges remaining)
open Reply (Outcome)
open Partition (view Slices Remainder)
open Interleaving.Execution (start)

variable {launch : Prefix.Certificate source p entry}

/-- A physical plan for the absolute lexical intervals. Its
    history accounts for the jobs actually issued, including an
    early end to the launch list when a nested gate declines. -/
def Realizes (plan : Plan) (p : Checked) (v : Values) (log : List Stamp) (signal : Outcome) :=
  ∃ windows last, Slices v.base (ranges v plan.children) windows ∧ Remainder v.base last (remaining v plan.foreground) ∧
    Receipt p v log [] plan.children plan.foreground windows last signal

/-- A failed lexical check refuses before dispatch. Otherwise
    the journal contains each issued worker's complete subtrace
    and the parent handles their combined outcome. -/
def Account (cert : Observe.Certificate launch) (v : Values) (log : List Stamp) (finish : Returned) :=
  if launch.plan.fits v then
    ∃ signal, Realizes launch.plan p v log signal ∧ Handled cert.observe p [] log (view v.base) finish signal
  else finish.ok = false

theorem account (cert : Observe.Certificate launch) (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots)
    (size : v.base.length < UInt64.size) (run : Part p [] log (start launch.body.proc slots banks) finish) :
    Account cert v log finish := by
  let c := launch.caller
  let e := c.path.exit
  let q := launch.body.proc
  have result := Part.passes c args run
  dsimp only at result
  unfold Account
  split <;> rename_i fit <;> simp only [fit,↓reduceIte] at result
  rotate_left
  · exact result
  obtain ⟨s,bs,known,len,part⟩ := result
  let call := e.invoke q s banks
  have pre := e.inputs c.nonempty c.root c.cuts known fit
  have captured : Sent v launch.plan.workers c.tree (e.arguments s) := sent c (fun _ _ hit => e.read known hit)
  have tile := Plan.tiles c.linked_ size fit
  obtain ⟨views,last,parts,ranges_,remainder_⟩ := tile.parts (Partition.Represents.self v.base) (fun _ => rfl)
  have received := delivers (stack := [call.back]) (banks := bs) (saved := [call.save]) cert.replies parts size pre captured part
  obtain ⟨_,_,h,ready,done,parent,codes,signals⟩ := received.1 c.nonempty
  obtain ⟨flag,mark⟩ := codes _ cert.observe.mark
  exact ⟨_,⟨views,last,ranges_,remainder_,signals⟩,Part.handles cert.observe mark parent len done ready⟩

end Vive.Compiler.Correspondence.Tasks.History
