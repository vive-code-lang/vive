-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Binding
import ViveProofs.Renderer.Views.Region.Loop

/-!
# The admitted native input is ready for every Core instruction

The seed is either an existing typed value or a checked
representation. Every field read produces a representation that
fits its declared precision. The shape test supplies both the
unwrapped address multiplication and the complete byte span
used by the source instruction at every index.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open C.Views.Region
open Native.ViewC.Region (arg recipe initial lane Covered)
open IEEE.Ambient (bits)

def logical (args : Args) (views : Nat → ByteView) (m : Memory) : Reference.Ambient.Region.Input := ⟨args.values,views,m,0⟩

variable {k : Kernel} (args : Args) (views : Nat → ByteView) (m : Memory)

theorem numeric (val : C.Views.Region.Integer) :
    (logical args views m).word (arg val) = val.eval args.values := by cases val <;> rfl

theorem seed_bits (d : Data) :
    (logical args views m).seed d.p (initial d) = bits d.p (d.seed.eval args.values) := by
  cases eq : d.seed <;> simp only [initial,eq]
  · rfl
  · split <;> rfl

theorem logical_index (r : Sample) (p : IEEE.Precision) (i : Nat) :
    (lane p r).point (logical args views m) i = IEEE.Ambient.Reduction.position r.shift args.values i := by
  unfold lane Reference.Ambient.Region.Lane.point Reference.Ambient.Region.Address.ofShift
  cases r.shift <;> rfl

theorem values (d : Data) : (recipe d).samples (logical args views m) = words d args.values views m := by
  funext i
  simp only [recipe,Reference.Ambient.Region.Plan.samples,words,lanes,Data.constants,List.map_map,Function.comp_def,Reference.Ambient.Region.Lane.word,logical_index]
  simp only [logical,lane,field]

theorem meaning (d : Data) (host : IEEE.Ambient.Formula.Host σ) :
    (recipe d).sum (logical args views m) host = reduction d args.values views m host := by
  unfold Reference.Ambient.Region.Plan.sum reduction
  rw [values]
  simp only [recipe,numeric,seed_bits]
  rfl

theorem representation (view : ByteView) (m : Memory) (p : IEEE.Precision) (big : Bool) (i : Nat) :
    (view.wordAt m i (layout p big)).toNat < 2^p.width := by
  rw [← FieldSlice.pack_wordAt]
  have b := FieldSlice.pack_lt (FieldSlice.regionOctets view m i (layout p big))
  rw [show (FieldSlice.regionOctets view m i (layout p big)).length = bytes p by simp [FieldSlice.regionOctets,field]] at b
  have same : 256^(bytes p) = 2^p.width := by cases p <;> decide
  rwa [same] at b

variable {args views m}

theorem seed_ok (covered : Covered k) (accepted : k.shape.admits args) :
    (recipe k.data).seedFits (logical args views m) := by
  have tests : ∀ c ∈ k.shape.tests, c.1.eval args.values ≤ c.2 := by
    simp only [Shape.admits,Shape.ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at accepted
    exact accepted.1
  unfold Covered at covered
  simp only [recipe,Reference.Ambient.Region.Plan.seedFits,initial]
  cases t : k.data.seed with
  | literal => rw [t] at covered; exact covered
  | port i =>
    rw [t] at covered
    by_cases typed : (C.Views.Region.Kind.scalar k.data.p,i) ∈ k.data.params
    · simp [typed]
    simp only [typed,↓reduceIte]
    rcases covered with bad|large|⟨b,used,which,bound⟩
    · contradiction
    · rw [large]; exact UInt64.toNat_lt (args.values i)
    · have le := tests b used
      rw [which,UInt64.le_iff_toNat_le] at le
      exact Nat.lt_of_le_of_lt le bound

theorem ready (covered : Covered k) (agree : k.Agrees)
    (inputs : Inputs k.data args views m) (accept : k.shape.admits args) :
    Reference.Ambient.Region.Ready (recipe k.data) (logical args views m) := by
  refine ⟨seed_ok covered accept,?_⟩
  intro i entered lt s used
  obtain ⟨x,xIn,rfl⟩ := List.mem_map.mp used
  rw [show (recipe k.data).initial = arg k.data.initial from rfl,numeric] at entered
  have span := every_read agree inputs accept entered lt x xIn
  have limit := UInt64.toNat_lt (args.views x.stream).len
  rw [(inputs.same x xIn).length] at limit
  have width := UInt64.toNat_lt (bytes k.data.p).toUInt64
  rw [(size _).1] at width
  simp only [Reference.Ambient.Region.Lane.fits,Reference.Ambient.Region.Lane.word,logical_index,point_eq]
  simp only [lane,field,recipe,logical]
  exact ⟨width,by omega,span,representation _ _ _ _ _⟩

end ViveProofs.Renderer.Views.Region
