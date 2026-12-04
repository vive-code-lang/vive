-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical.Fields
import Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues.Representation

/-!
# Profiles guaranteed by the physical representation judgment

The depth controls how many layers of physical fields appear as
facts. Each known word, occupied record, stored tag and nominal
carrier follows from the inhabited physical layout.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical

open Core Reference
open FrameOccupancy.Composition (Layout Shaped layout Inputs)


def layer (child : Describe) (at_ : Place) : Layout → Format Place
  | .word => Format.only at_ (.word .word)
  | .reference t => child t (.deref at_)
  | .product ts => product child at_ ts
  | .choice ts => variants child at_ ts
  | _ => [[]]

theorem layer_holds (correct : Correct rs (Place.read s) θ child)
    (get : Place.read s at_ = some v) (shape : Shaped rs l v) : (layer child at_ l).holds θ (Place.read s) := by
  unfold layer
  split
  · cases shape
    exact (Format.only_iff _ _).mpr ⟨_,get,Domain.contains_word _⟩
  · cases shape with
    | reference inner => exact correct _ _ _ (by simp [Place.read,get,targetOf]) inner
  · exact product_hold correct get shape
  · exact variants_hold correct get shape
  · exact ⟨[],.head _,by simp [Clause.holds]⟩

def describe (rs : List Core.Record) (ix : Index) : Nat → Describe
  | 0,t,at_ => [attached ix t at_]
  | n+1,t,at_ => Format.both [attached ix t at_] (layer (describe rs ix n) at_ (layout rs t))

theorem correct (covers : Covers rs ix θ) (depth : Nat) : Correct rs (Place.read s) θ (describe rs ix depth) := by
  induction depth with
  | zero => exact fun _ _ _ loc item => ⟨_,.head _,attached_sound covers loc item⟩
  | succ n ih =>
    intro _ _ _ loc item
    exact (Format.both_iff _ _).mpr ⟨⟨_,.head _,attached_sound covers loc item⟩,layer_holds ih loc item⟩

def parameters (rs : List Core.Record) (ix : Index) (depth : Nat) (d : Proc) (live : Slot → Bool)
    (show_ : Nat → Bool) : Profile Place :=
  d.args.zipIdx.filterMap fun (param,i) =>
    if live param && show_ i then some (describe rs ix depth param.ty (.slot i)) else none

theorem parameters_hold {live : Slot → Bool} {show_ : Nat → Bool} {s out : Slots}
    (covers : Covers rs ix θ) (args : Typed.Parameters rs d live s) (visible : ∀ i : Nat, show_ i → out[i]! = s[i]!) :
    Agrees (parameters rs ix depth d live show_) θ out := by
  intro fmt inside
  obtain ⟨⟨param,i⟩,member,term⟩ := List.mem_filterMap.mp inside
  dsimp at term
  split at term <;> try contradiction
  rename_i both
  cases term
  obtain ⟨present,public_⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨v,found,item⟩ := (args i param (List.mem_zipIdx_iff_getElem?.mp member)).get present
  exact correct covers depth _ _ _ ((visible i public_).trans found) item

private def visibleRoles (rs : List Core.Record) (ix : Index) (d : Proc) (live : Slot → Bool) (show_ : Nat → Bool) :=
  parameters rs ix 3 d live show_ ++ HostValues.representation rs d.args live show_

private theorem values_hold {show_ : Nat → Bool} {raw out : Slots} (covers : Covers rs ix θ)
    (params : Typed.Parameters rs d live raw) (public_ : ∀ i : Nat, show_ i → out[i]! = raw[i]!) :
    Agrees (visibleRoles rs ix d live show_) θ out :=
  List.forall_mem_append.mpr ⟨parameters_hold covers params public_,HostValues.supported params public_⟩

def entry (rs : List Core.Record) (ix : Index) (d : Proc) :=
  visibleRoles rs ix d Slot.live (fun _ => true)

def output (rs : List Core.Record) (ix : Index) (sig : Exact.Signature) (d : Proc) (bit : Bool) :=
  visibleRoles rs ix d (d.liveOnExit bit) sig.projection.contains

theorem inputs_hold (covers : Covers rs ix θ) (args : Inputs rs d s) : Agrees (entry rs ix d) θ s :=
  values_hold covers (Typed.input_parameters args) (fun _ _ => rfl)

theorem output_holds (covers : Covers rs ix θ) (out : Typed.Parameters rs d (d.liveOnExit bit) s) :
    Agrees (output rs ix sig d bit) θ (sig.projection.project s) :=
  values_hold covers out (fun _ h => by rw [Exact.Projection.slot,if_pos h])

end Vive.Compiler.Correspondence.Lexical.Owned.Results.Physical
