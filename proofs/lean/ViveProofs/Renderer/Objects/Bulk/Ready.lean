-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Bulk.Worker
import Vive.C.Objects.Bulk.Execution

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Bulk Machine

def LimitAt (s : Slots) (v : UInt64) : Vive.Core.Arg → Prop
  | .lit n => n = v
  | .reg t => s[t]? = some (some (.number v))

structure Progress (p : Counter c g) (j : Job) (s : Slots) (i : UInt64) : Prop where
  cursor : s[p.cursor]? = some (some (.number i))
  bound : LimitAt s j.stop p.bound
  dst : s[p.dst]? = some (some (.descriptor j.dst))
  temp : p.temp < s.size

def Ready (p : Cycle c g) (base : Bases) (f : Frame) :=
  ∃ j : Job, j.width = g.width ∧ Progress p.toCounter j f.slots j.first ∧
    f.slots[p.src]? = some (some (.descriptor j.src)) ∧ (j.accepts base → j.Fits f.heap)

/-- A finite traversal of the original labels. -/
def Path (c : Code) (base : Bases) (f w : Frame) :=
  ∃ n, Bulk.cold c base n f = .running w

/-- Each shortcut resumes at a checked state with the same complete slot file and heap. -/
def Shortcut (c : Code) (g : Gate) (base : Bases) (s : Slots) (m : Memory) :=
  ∀ label, ∃ f, g.enter c.worker.vars base ⟨label,s,m⟩ = some f ∧ Path c base ⟨g.header,s,m⟩ f

def Safe (p : Pair h c) (base : Bases) (f : Frame) :=
  (∀ n, Bulk.cold c base n f ≠ .undefined) ∧
  ∀ n w, Bulk.cold c base n f = .running w → w.label = p.gate.header →
    Shortcut c p.gate base w.slots w.heap

def sameStorage (a b : Frame) := a.slots = b.slots ∧ a.heap = b.heap

inductive Together (running : Frame → Frame → Prop) : Status → Status → Prop where
  | pending (same : running f g) : Together running (.running f) (.running g)
  | returned : Together running (.returned ok s heap) (.returned ok s heap)

end ViveProofs.Renderer.Objects.Bulk
