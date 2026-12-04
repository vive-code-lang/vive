-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Effects
import Vive.Core.Typing.Positions.Carrier
import Vive.Core.Typing.Positions.Use

/-! A named descriptor supporting a surviving position cannot be
    dropped or retired. A call must return an already-live descriptor. -/
namespace Vive.Core.Typing

variable {g : Env} {f : Frame} {op : Op} {src : Roots} {i j : Nat}

structure PositionScope (g : Env) : Prop where
  signature : Signature g
  layout : g.slots = g.caller.slots.toArray
  nominals : Nominals g
  protects : Protects g

/-- A position names its descriptor independently of any projected field
    slots that an in-place record transfer may temporarily close. -/
def DescriptorHomes (g : Env) :=
  ∀ i src, (g.ty i).isLoan = false → g.roots i = some src → ∀ j ∈ src.roots, (g.slot j).placeHome = none

instance : Decidable (DescriptorHomes g) :=
  decidable_of_iff (∀ i ∈ List.range g.slots.size, (g.ty i).isLoan = false → ∀ src ∈ (g.roots i).toList,
    ∀ j ∈ src.roots, (g.slot j).placeHome = none) (by
      constructor
      · exact fun h i src own hit => h i (List.mem_range.mpr (roots_bound hit)) own src (Option.mem_toList.mpr hit)
      exact fun h i _ own src member => h i src own (Option.mem_toList.mp member))

theorem occupied_parent (value : f[i]? = some (.loan src)) (root : j ∈ src.roots) : ¬Available f j := by
  intro free
  have assigned := Array.mem_of_getElem? value
  obtain ⟨_,bad,_⟩ := free (.loan src) (by simpa using assigned) root
  contradiction

private theorem cleanup_kind (clean : cleanSlot g i) : (g.ty i).isLoan = false := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp clean).2 with word | owner
  · rw [eq_of_beq word]; rfl
  rw [eq_of_beq owner]; rfl

theorem PositionScope.keeps (scope_ : PositionScope g) (header : CalleeSignature g op) (types : HasOperands g op) (reads : PositionUse g f op)
    (loan : (g.ty j).isLoan) (at_ : (result g f op ok)[i]? = some (.loan src)) (parent : j ∈ src.roots)
    (live : Holds f j true) (required : (.take,j) ∉ (operands op).1) : Holds (result g f op ok) j true := by
  rcases result_at g f op ok j with same | ⟨v,here,site⟩
  · unfold Holds; rw [same]; exact live
  cases site with
  | called pair cap =>
    obtain ⟨d,found,app⟩ := types.1
    simp only [found,Option.getD_some] at pair cap
    have kept := capture_descriptor (ok := ok) (header d (Option.mem_toList.mpr found)) app pair (reads.arguments found _ pair) loan live
    rw [kept] at cap
    contradiction
  | cleanup clean => rw [cleanup_kind clean] at loan; contradiction
  | write port => exact ⟨_,here,writeState_occupied _ _ _⟩
  | take port => exact (required port).elim
  | clear port =>
    rcases reads.clears _ port with free | forget
    · exact (occupied_parent at_ parent free).elim
    have no := scope_.protects _ (types.2.1 _ port) loan
    exact Bool.noConfusion (no.symm.trans forget)

private theorem home_member (partition : Check.partition g.slot a ids) (hit : i ∈ ids) :
    (g.slot i).placeHome.isSome := by
  obtain ⟨k,bound,eq⟩ := List.mem_iff_getElem.mp hit
  have field : (i,k) ∈ ids.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨bound,eq⟩)
  have assigned : (g.slot i).placeHome = some (a,k) := eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp partition).2 _ field)
  simp [assigned]

theorem protected_take (homes : (g.slot j).placeHome = none) (types : HasOperands g op) (reads : PositionUse g f op)
    (loan : (g.ty j).isLoan) (assigned : f[i]? = some (.loan src)) (parent : j ∈ src.roots) :
    (.take,j) ∉ (operands op).1 := by
  intro port
  rcases reads.takes _ port with inPlace | free
  · have hit := take_edit port
    unfold partitioned at inPlace
    split at inPlace <;> try contradiction
    · simp [group] at hit
      have placed := home_member inPlace hit
      simp [homes] at placed
    simp [group] at hit
    subst j
    rw [fields_own types.1.2] at loan
    contradiction
  exact occupied_parent assigned parent free

end Vive.Core.Typing
