-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceHistory
import Vive.Core.Reference.FrameOccupancy.Composition.FrameProof

/-! Typed values along the physical path of one frame. A call edge
    summarizes the return into the suspended frame. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def ValuesAt (rs : List Record) (d : Proc) (slots : Slots) :=
  ∀ i v, liveAt slots i = .ok v → Shaped rs (layout rs (Check.slotAt d i).ty) v

theorem Matches.valuesAt (h : Matches rs args (factsAt rs d rows pc) slots) : ValuesAt rs d slots :=
  fun _ _ seen => h.typedSlot (source_slot seen)

def TypedStep (rs : List Record) (q : CheckedProc) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  (∃ policy, RawStep q policy pc s dst t) ∧ ValuesAt rs q.decl t

structure ValuePath (rs : List Record) (q : CheckedProc) (initial : Slots) (pc : Nat) (slots : Slots) : Prop where
  entry : ValuesAt rs q.decl initial
  visits : Analysis.Visit (TypedStep rs q) initial pc slots

variable {initial : Slots}

theorem ValuePath.start {q : CheckedProc} (seen : ValuesAt rs q.decl initial) : ValuePath rs q initial 0 initial :=
  ⟨seen,.entry⟩

theorem ValuePath.step (here : ValuePath rs q initial pc s) (raw : RawStep q policy pc s dst t)
    (seen : ValuesAt rs q.decl t) : ValuePath rs q initial dst t :=
  ⟨here.entry,here.visits.next ⟨⟨_,raw⟩,seen⟩⟩

end Vive.Core.Reference.FrameOccupancy.Composition
