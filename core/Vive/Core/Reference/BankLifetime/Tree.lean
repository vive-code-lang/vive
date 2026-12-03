-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Private
import Vive.Core.Reference.BankLifetime.Operations
import Vive.Core.Reference.Interleaving.HostState

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Task Activation Saved World)
open Machine (Continuation)
open Table (frame pair Flow)

/-- Only the receiving frame holds the bank of a passed argument.
    The saved copy in the caller is replaced on either ordinary return. -/
def savedBanks : List Continuation → List Saved → Table
  | k :: ks, s :: ss => pair (frame k.caller.slots s.banks k.args) (savedBanks ks ss)
  | _,_ => Table.empty

def current (a : Activation) (skip : List Nat := []) : Table :=
  pair (frame a.frame.slots a.banks skip) (savedBanks a.stack a.saved)

/-- All places where an allocation can currently be used, including
    parked frames that will become active after calls or worker joins. -/
def positions : Task → Table
  | .active a => current a
  | .returned (.returned _ slots) _ banks => frame slots banks
  | .returned (.fault _) .. => Table.empty
  | .joining a site _ l r => pair (positions l) (pair (positions r) (current a (site.left.slots ++ site.right.slots)))

abbrev Transition (t : Task) (w : World) (u : Task) (z : World) :=
  Flow (positions t) w.nextBank (positions u) z.nextBank

variable {t u : Task} {a : Activation} {i : Nat}

theorem occurs (selected : Interleaving.Hosted.focus path t = some a) (found : a.banks[i]? = some r) :
    (positions t).Occurs ⟨r,a.frame.slots[i]!⟩ := by
  induction path generalizing t with
  | nil =>
    cases t <;> cases selected
    exact Table.pair_occurs.mpr (.inl (Table.frame_occurs found))
  | cons choice tail ih =>
    cases t <;> cases choice <;> try contradiction
    · exact Table.pair_occurs.mpr (.inl (ih selected))
    · exact Table.pair_occurs.mpr (.inr (Table.pair_occurs.mpr (.inl (ih selected))))

theorem started (ready : Ready args) (size : args.size ≤ base.nextBank) :
    (positions (.active (start base q args grants))).Valid (base.nextBank+q.decl.locals.length) := by
  let a := start base q args grants
  have valid : Valid a := initial_valid size ready
  apply Table.Flow.pad.valid
  refine ⟨⟨Table.frame_unique.mpr valid.names,?_⟩,?_⟩
  · rintro x ⟨i,h⟩
    change Nat at i
    obtain ⟨_,at_,_⟩ := Table.frame_get.mp h
    have where_ := initial_name at_
    have bound := (Array.getElem?_eq_some_iff.mp at_).1
    rw [width] at bound
    simp only [Resident.name,where_,System.Row.empty,initialName]
    split <;> omega
  · rintro x ⟨i,h⟩
    obtain ⟨_,at_,slot⟩ := Table.frame_get.mp h
    change Minted x.row x.value
    exact slot ▸ valid.issued i _ at_

theorem Advances.transition (next : Advances a w y n t z) : Transition (.active a) w t z := by
  cases next with
  | wait => exact .same _ _
  | next edge proc stack saved width cursor later =>
    unfold Transition positions current
    rw [stack,saved,cursor]
    exact (Table.Flow.frame later).left _

end Vive.Core.Reference.BankLifetime
