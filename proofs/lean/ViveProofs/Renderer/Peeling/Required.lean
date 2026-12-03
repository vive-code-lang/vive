-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Peeling.Worker
import ViveProofs.Renderer.Peeling.Edges
import ViveProofs.Renderer.Peeling.Guards

/-! The interval required by a reached physical label. A neutral
    transfer preserves the interval when it leaves both cells alone.
    Calls preserve it on both exits by excluding borrowed aliases. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {p : Plan} {a : Address} {site : Invocation} {s : Store}

abbrev Required (p : Plan) (a : Address) (label : String) (s : Store) :=
  ∀ b, p.need label = some b → Holds b a s

theorem unrestricted (empty : p.need label = none) : Required p a label s := by
  intro b h; rw [empty] at h; cases h

theorem interval (known : p.need label = some d) (band : Holds d a s) : Required p a label s := by
  intro b h
  cases Option.some.inj (known.symm.trans h)
  exact band

private theorem move (h : Holds b a s) (i : t (a b.counter.index) = s (a b.counter.index))
    (n : t (a b.counter.limit) = s (a b.counter.limit)) : Holds b a t := by
  simpa only [Holds,TripValue,Reads,i,n] using h

private theorem keeps (h : p.Keeps a pc b) (prev : Required p a pc s) (next : label ∈ edges b)
    (stable : ∀ i, Stable a i b → t i = s i) : Required p a label t := by
  intro d found
  obtain ⟨hit,first,last⟩ := h label next d (by simp [found])
  exact move (prev _ hit) (stable _ first) (stable _ last)

theorem reaches (h : p.Keeps a pc (.transfer f)) (prev : Required p a pc s)
    (ran : f.exec a s ops = some out) : Required p a out.label out.store :=
  keeps h prev (edge ran) fun _ stable => preserved stable ran

def Receipt (p : Plan) (site : Invocation) (a : Address) (s : Store) :=
  ∀ flag out, Required p a (site.exit flag) (site.restore a s out)

theorem lends (h : p.Keeps a pc (.call site)) (prev : Required p a pc s) : Receipt p site a s := by
  intro flag out
  apply keeps h prev (exit_edge site flag)
  intro i hit
  change site.referent a i = none at hit
  simp [Invocation.restore,hit]

abbrev coord (p : Plan) := Control.Layout.mapped p.label
inductive Flow (p : Plan) (a : Address) : Option Exit → Option Exit → Prop where
  | missing : Flow p a none none
  | next (h : Required p a e.label e.store) : Flow p a (some e) (some ((coord p).exit e))

end ViveProofs.Renderer.Peeling
