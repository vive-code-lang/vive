-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Ordered.Checker
import Vive.C.Mapped.Worker.Public

namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped (Wrapper)

def Form (w : Wrapper) (c : Context) :=
  w.mode c.worker ∧ w.arity + w.count = c.proc.decl.args.length ∧
  (∀ input ∈ inputs c.proc, input.1 < w.arity) ∧
  (∀ i ∈ List.range w.count, (w.arity+i,.word) ∈ results c.proc true) ∧
  (∀ i ∈ (w.errors.getD []).filterMap id, (i,.word) ∈ results c.proc false)

instance : Decidable (Form w c) := by unfold Form; infer_instance

inductive Workers (u : Inventory) (key : Key) where
  | ordinary (g : Group u key)
  | ordered (c : Ordered.Certificate u key)

def Workers.root : Workers u key → Context
  | .ordinary g => g.root
  | .ordered c => c.root

def Workers.keys : Workers u key → List Key
  | .ordinary g => g.keys
  | .ordered _ => [key]

theorem Workers.selected (workers : Workers u key) : u.lookup key = some workers.root := by
  cases workers with
  | ordinary g => exact g.selected
  | ordered c => exact c.selected

def checkWorkers (u : Inventory) (key : Key) : Result (Workers u key) := do
  let isVersioned := (Vive.C.Mapped.Body.find u.unit key.2).any
    (fun w => w.blocks.any (fun (_,b) => b matches .ordered ..))
  if isVersioned then return .ordered (← Ordered.certify u key)
  return .ordinary (← group u key)

structure Entry (u : Inventory) (name : String) (w : Wrapper) where
  group : Workers u (name,w.call.target)
  form : Form w group.root

def attach (u : Inventory) (name : String) (w : Wrapper) : Result (Entry u name w) := do
  let g ← checkWorkers u (name,w.call.target)
  if h : Form w g.root then return ⟨g,h⟩
  else throw "mapped public invocation and worker signature disagree"

end Vive.Core.Native.MappedC.Bodies
