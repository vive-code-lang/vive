-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating.Hosted.Optimized
import ViveProofs.Renderer.Floating.Hosted.Worker

/-!
# Initial values for a reconstructed mixed worker

An unchanged public parameter signature preserves the entry arity,
occupancy and type at each position. For the numerical carriers of
the target, a raw value has the same physical type in either graph's
record environment. This constructs the target's initial frame from
the source's typed argument tuple.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Native
open Vive.Compiler.RenderedFloating (SameParameters key)
open FrameOccupancy.Composition (Shaped layout)
open Native.FloatingC.Workers (storage Signature)
open Native.FloatingC.Hosted (Image)

theorem columns (h : SameParameters a b) : a.args.length = b.args.length := by
  simpa using congrArg List.length h

theorem counterpart {i : Nat} (pin : SameParameters a b) (slot : b.args[i]? = some v) :
    ∃ x, a.args[i]? = some x ∧ x.ty = v.ty ∧ x.live = v.live := by
  have s := congrArg (fun xs : List (Ty × Bool) => xs[i]?) pin
  simp only [List.getElem?_map,slot,Option.map_some] at s
  obtain ⟨x,hit,eq⟩ := Option.map_eq_some'.mp s
  exact ⟨x,hit,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem numerical [Resources] (kind : storage ty = some carrier)
    (h : Shaped old (layout old ty) v) : Shaped target (layout target ty) v := by
  cases ty <;> try contradiction
  all_goals cases h <;> constructor

theorem inputs {t : Image p name sym u} (pin : SameParameters d t.proc.decl)
    (entry : FrameOccupancy.Composition.Inputs rs d args) : Inputs t args := by
  refine ⟨entry.arity.trans (columns pin),?_,?_,?_⟩
  · intro i slot pos
    obtain ⟨x,old,_,live⟩ := counterpart pin pos
    exact (entry.present _ _ old).trans live
  · intro i slot pos live bytes
    obtain ⟨x,old,ty,mode⟩ := counterpart pin pos
    exact entry.views _ _ old (mode.trans live) (by rwa [ty])
  · intro i slot pos live
    obtain ⟨x,old,ty,mode⟩ := counterpart pin pos
    obtain ⟨v,read,sh⟩ := entry.stored _ _ old (mode.trans live)
    rw [ty] at sh
    have h : i < t.root.worker.params.length := by
      rw [Group.count]
      exact (List.getElem?_eq_some_iff.mp pos).1
    exact ⟨v,read,numerical (Group.declared (getElem?_pos t.root.worker.params i h) pos) sh⟩

end ViveProofs.Renderer.Floating.Hosted
