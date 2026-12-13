-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating
import ViveProofs.Renderer.Floating.Flow.Initial

/-!
# Initial values for a reconstructed mixed worker

An unchanged public parameter signature preserves the entry arity,
occupancy and type at each position. For the numerical carriers of
the target, a raw value has the same physical type in either graph's
record environment. This constructs the target's initial frame from
the source's typed argument tuple.
-/

namespace ViveProofs.Renderer.Floating.Flow

open Vive.Core Reference Native
open Vive.Compiler.RenderedFloating (SameParameters key)
open FrameOccupancy.Composition (Shaped Layout layout)
open Native.FloatingC.Flow (storage Signature)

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
  case integer d =>
    change Shaped old (Layout.integer d.storage) v at h
    change Shaped target (Layout.integer d.storage) v
    unfold Layout.integer at *
    split at h <;> rename_i test <;> simp [test] <;> cases h <;> constructor
  all_goals cases h; constructor

theorem Inputs.transfer [Resources] (sig : Signature q w) (pin : SameParameters d q.decl)
    (entry : Inputs rs d args) : Inputs target q.decl args := by
  refine ⟨⟨entry.arity.trans (columns pin),?_,?_,?_⟩,?_⟩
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
    have var := getElem?_pos w.params i ((arity sig) ▸ (List.getElem?_eq_some_iff.mp pos).1)
    exact ⟨v,read,numerical (param_type sig var pos) sh⟩
  · intro i slot n pos read
    obtain ⟨x,old,ty,_⟩ := counterpart pin pos
    rw [←ty]
    exact entry.canonical _ _ _ old read

end ViveProofs.Renderer.Floating.Flow
