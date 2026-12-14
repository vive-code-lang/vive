-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.ByteProbe
open Machine Adapter

def callCode (name : String) (actuals : List Nat) : List Instr :=
  [.step (.call name [] actuals []) 1 2,.ret true,.ret false]

variable {p : Checked} {q : CheckedProc}

theorem transmits {I : Type} {spec : I → Call} (sub : Worker p (Implementation spec p)) (c : Body q (callCode sub.name args) 0)
    (input output : Slots) (x : I) (call : spec x = ⟨before_,m,policy,units,true,after_,m⟩)
    (pass : (args.map (input[·]!)).toArray=before_) (width : args.length≤after_.size)
    (receive : restoreArgs input args after_=output) :
    Returns p policy (sub.cert.cost.bound units+2) (frame q input) m true output m := by
  have rest : Returns p policy 1 ⟨q,1,output⟩ m true output m :=
    ⟨_,ret (c.site 1),by simp [Prefix]⟩
  have e := sub.cert.executes x
  rw [call] at e
  rw [frame,entry_vacant_locals c.vacant,Array.replicate_zero,Array.append_empty]
  exact sub.call (c.site 0) pass e width receive rest

end Vive.Core.Reference.Library.ByteProbe
