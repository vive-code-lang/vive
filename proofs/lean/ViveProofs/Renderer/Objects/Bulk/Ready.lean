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

def Outside (temps : List Nat) (s t : Slots) := ∀ n, n ∉ temps → s[n]? = t[n]?

/-- A shortcut can resume at any reached checked state. A finished
    copy may also omit writes to private scratch. -/
def Shortcut (c : Code) (g : Gate) (base : Bases) (temps : List Nat) (s : Slots) (m : Memory) :=
  ∀ label, (∃ f, g.enter c.worker.vars base ⟨label,s,m⟩ = some f ∧ Path c base ⟨g.header,s,m⟩ f) ∨
    g.fill = none ∧ ∃ a b mem, g.enter c.worker.vars base ⟨label,s,m⟩ = some ⟨g.finish,a,mem⟩ ∧
      Path c base ⟨g.header,s,m⟩ ⟨g.finish,b,mem⟩ ∧ Outside temps a b

def Safe (p : Pair h c) (base : Bases) (temps : List Nat) (f : Frame) :=
  (∀ i ∈ temps, c.worker.params.length ≤ i) ∧
  (∀ n, Bulk.cold c base n f ≠ .undefined) ∧
  ∀ n w, Bulk.cold c base n f = .running w → w.label = p.gate.header →
    Shortcut c p.gate base temps w.slots w.heap

def Same (arity : Nat) (s t : Slots) := ∀ i < arity, s[i]? = t[i]?

inductive Together (arity : Nat) : Status → Status → Prop where
  | pending : Together arity (.running f) (.running g)
  | returned (same : Same arity s t) : Together arity (.returned ok s heap) (.returned ok t heap)

end ViveProofs.Renderer.Objects.Bulk
