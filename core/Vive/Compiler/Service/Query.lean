-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Profiles

/-! Every instruction or parsed worker effect reads a finite sequence
    of launch decisions. The same tests partition the launch domain
    and determine agreement between configurations. -/
namespace Vive.Compiler.Service.Launch
open Vive.Runtime.Service (RunOptions)

inductive Query where
  | fixed
  | branch
  | allocator
  | bank (key : Key)
  | channel
  | cancel
  | submit
  /-- Reference primitives receive the whole transaction event. -/
  | transaction
  /-- May block without consulting a launch option. -/
  | publication
  deriving DecidableEq, Inhabited

@[inline] def Query.tests : Query → List Test
  | .fixed | .publication => []
  | .branch => [.flag .branch]
  | .allocator => [.flag .allocation]
  | .bank key => [.flag .allocation,.deny key]
  | .channel => [.flag .channelIO]
  | .cancel => [.flag .cancel]
  | .submit => [.flag .deliver,.flag .ack]
  | .transaction => [.flag .cancel,.flag .deliver,.flag .ack]

def Query.read (q : Query) (cfg : RunOptions) := q.tests.map (Test.read cfg)

theorem Query.answer {s : Domain} {q : Query} (ok : Ready s q.tests) (seen : s.has cfg) :
    q.read cfg = q.read s.value := List.map_congr_left (fun k mem => ok k mem cfg seen)

theorem Query.bank_agrees (h : (Query.bank key).read c = (Query.bank key).read d) :
    c.allocation = d.allocation ∧ (c.deny == some key) = (d.deny == some key) :=
  ⟨(List.cons.inj h).1,(List.cons.inj (List.cons.inj h).2).1⟩

end Vive.Compiler.Service.Launch
