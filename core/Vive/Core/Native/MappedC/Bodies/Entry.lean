-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Group
import Vive.C.Mapped.Worker.Public

namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped (Wrapper)

def Form (w : Wrapper) (c : Context) :=
  w.mode c.worker ∧ w.arity + w.count = c.proc.decl.args.length ∧
  (∀ input ∈ inputs c.proc, input.1 < w.arity) ∧
  (∀ i ∈ List.range w.count, (w.arity+i,.word) ∈ results c.proc true)

instance : Decidable (Form w c) := by unfold Form; infer_instance

structure Entry (u : Inventory) (name : String) (w : Wrapper) where
  group : Group u (name,w.call.target)
  form : Form w group.root

def attach (u : Inventory) (name : String) (w : Wrapper) : Result (Entry u name w) := do
  let g ← group u (name,w.call.target)
  if h : Form w g.root then return ⟨g,h⟩
  else throw "mapped public invocation and worker signature disagree"

end Vive.Core.Native.MappedC.Bodies
