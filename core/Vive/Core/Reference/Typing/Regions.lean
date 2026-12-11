-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Progress
import Vive.Core.Reference.Interleaving.Objects
import Vive.Core.IR.Object.Proof

/-! An immutable host string has its own region. The actually edited
    byte descriptors belong to the complement of these regions, even
    when they travel in a nested aggregate or a saved caller. -/
namespace Vive.Core.Reference.Typed
open Typing

structure Regions (r : Resources) (source mem : Memory) : Prop where
  ordinary : ∀ i, r.bytes i ↔ ∀ v, r.text v → ByteRegion.stored i ≠ v.region
  kept : ∀ v, r.text v → Reference.Backing.Unchanged source mem v

variable {r : Resources}

theorem Regions.cast {a b : Resources} (h : Regions a source m) (text : b.text = a.text) (bytes : b.bytes = a.bytes) :
    Regions b source m :=
  ⟨fun i => by rw [bytes, text]; exact h.ordinary i, fun v => by rw [text]; exact h.kept v⟩

theorem Regions.fresh (h : Regions r source m) : Fresh m op := by
  intro _ _ _
  apply (h.ordinary _).mpr
  intro v held
  exact (h.kept v held).valid.fresh

private theorem isolated {v : ByteView} (h : Regions r source m) (input : r.text v) (st : Realizes g f s)
    (shape : Typing.Shape g op) (ran : runOp policy s m op = .ok out) :
    Reference.Backing.Unchanged m out.mem v := by
  have valid := (h.kept v input).valid
  cases key : v.region
  case immutable => exact Reference.Backing.immutable key valid
  have apart {i view} (kind : FrameOccupancy.Composition.layout g.records (g.ty i) = .bytes)
      (read : readByteView s i = .ok view) : view.region ≠ v.region := by
    have allowed := st.byteRegion kind read
    cases place : view.region
    case immutable => simp [key]
    rw [place] at allowed
    exact (h.ordinary _).mp allowed v input
  have safe : ∀ i a b target, op = .returnOctets i a b → readByteView s i = .ok target → target.region ≠ v.region := by
    rintro i a b target rfl read
    exact apart (byte_layout (byte_of_lends shape.1)) read
  by_cases store : ∃ d i y l, op = .byteStore d i y l
  · obtain ⟨_, _, _, _, rfl⟩ := store
    obtain ⟨view, read, bound⟩ := Interleaving.observed_store ran
    have diff := apart (mutable_byte_layout shape) read
    have same : out.mem.regions[v.region]!.data = m.regions[v.region]!.data := by
      apply Array.ext_getElem?
      exact fun i => bound.outside _ i (fun loc => diff loc.1)
    exact ⟨bound.valid valid, congrArg ByteArray.mk same⟩
  by_cases object : ∃ obj, op = .object obj
  · obtain ⟨obj, rfl⟩ := object
    by_cases write : ∃ d i a t, obj = .write d i a t
    · obtain ⟨_, _, _, _, rfl⟩ := write
      refine ⟨Reference.Backing.persists ran (by simp [Operation.restore?]) valid, ?_⟩
      obtain ⟨view, read, next⟩ := Result.bind_ok ran
      have diff := apart (by rw [shape.1]; rfl) read
      obtain ⟨_, _, done⟩ := Result.bind_ok next
      dsimp only at done
      split at done
      · cases done; rfl
      simp only [pure_bind] at done
      obtain ⟨_, _, finish⟩ := Result.bind_ok done
      cases finish
      exact ByteRegion.set_other diff.symm _
    cases obj
    · exact Reference.Backing.lent_kept ran valid
    · apply Reference.Backing.restored_kept ran _ valid
      intro _ read
      exact apart (window_layout (Ty.elementLoan_spec shape.1).2.1) read
    all_goals
      rw [Interleaving.Objects.observed ran rfl rfl (fun _ _ _ _ eq => write ⟨_, _, _, _, eq⟩)]
      exact ⟨valid, rfl⟩
  exact Reference.Backing.unchanged ran (fun _ eq => object ⟨_, eq⟩)
    (fun _ _ _ _ eq => store ⟨_, _, _, _, eq⟩) safe valid

theorem Regions.advance (h : Regions r source m) (st : Realizes g f s)
    (shape : Typing.Shape g op) (ran : runOp policy s m op = .ok out) : Regions r source out.mem := by
  refine ⟨h.ordinary, fun v input => ?_⟩
  have kept := isolated h input st shape ran
  exact ⟨kept.valid, kept.same.trans (h.kept v input).same⟩

theorem Regions.textAt {f : Machine.Frame} (h : Regions r source m) (typed : WellTyped p root n)
    (active : Active p root n policy f.proc input f.pc f.slots) : TextAt f m := by
  intro op y z site
  unfold TextRegions
  split
  · have shape := (local_operands typed active.position.reached site).1.1
    exact ⟨fun v read => (h.kept v (active.physical.textRegion shape.1 read)).valid.1,
      fun v read => (h.kept v (active.physical.textRegion shape.2 read)).valid.1⟩
  · trivial

end Vive.Core.Reference.Typed
