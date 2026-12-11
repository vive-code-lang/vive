-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Outcome
import Vive.Core.Reference.FrameOccupancy.Lifetime
import Vive.Core.Reference.Interleaving.Closed
import Vive.Core.Reference.Interleaving.Runnable.Reader

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation Task)
open Ownership (Asset)
open Interleaving.Hosted (held)
open Interleaving.Schedule (run)

variable {a : Activation} {t : Task} {token : Nat} {r : System.Row} {xs : Array UInt64}

private theorem inFrame {s : Slots} (present : (Table.frame s banks skip).Occurs ⟨r,some (.owner token xs)⟩) :
    0 < (Asset.owner token).frame s := by
  obtain ⟨i,got⟩ := present
  obtain ⟨_,_,slot⟩ := Table.frame_get.mp got
  have size := (Asset.owner token).bounded (Ownership.inFrame slot)
  simp [slot,Asset.quota] at size
  omega

private theorem saved (present : (savedBanks stack ps).Occurs ⟨r,some (.owner token xs)⟩) :
    0 < weight (fun k => (Asset.owner token).frame k.caller.slots) stack := by
  induction stack generalizing ps with
  | nil => obtain ⟨_,h⟩ := present; contradiction
  | cons k ks ih =>
    cases ps with
    | nil => obtain ⟨_,h⟩ := present; contradiction
    | cons x ys =>
      rw [weight.cons]
      rcases Table.pair_occurs.mp present with here|there
      · have h := inFrame here; omega
      · have h := ih there; omega

private theorem living (present : (current a skip).Occurs ⟨r,some (.owner token xs)⟩) :
    0 < held (.active a) (.owner token) := by
  simp only [held,Interleaving.contents,Interleaving.Hosted.heldSlots_weight]
  rcases Table.pair_occurs.mp present with here|there
  · have h := inFrame here; omega
  · have h := saved there; omega

/-- The bank table omits forwarded positions. Every remaining resident
    owner contributes to the actual resource account. -/
theorem residentOwner (present : (positions t).Occurs ⟨r,some (.owner token xs)⟩) :
    0 < held t (.owner token) := by
  induction t with
  | active => exact living present
  | returned stop _ _ =>
    cases stop
    · exact inFrame present
    · obtain ⟨_,h⟩ := present; contradiction
  | joining caller _ _ left right il ir =>
    rw [Interleaving.Hosted.joining]
    rcases Table.pair_occurs.mp present with l|more
    · have h := il l; omega
    rcases Table.pair_occurs.mp more with r|caller
    · have h := ir r; omega
    · have h := living caller; omega

theorem unreleased (account : Ownership.Valid m (held t)) (live : (positions t).Holds key realm token xs) :
    token < m.owners ∧ token ∉ m.released.toList := by
  obtain ⟨_,_,_,at_,_⟩ := live
  have positive := residentOwner at_
  have qty := account.owners token
  split at qty
  · exact ⟨by assumption,fun h => by have := List.count_pos_iff.mpr h; omega⟩
  · omega

namespace Linked
open Interleaving.Runnable (boot)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {args : Slots}

/-- The alias of a once-captured bank generation cannot resolve after
    its global owner ID appears on the actual release log. This covers
    cleanup and a close by a nested worker as well as an explicit drop. -/
theorem Covered.released (plan : Covered p) (ok : Interleaving.Hosted.Certificate src p name)
    (typed : Inputs p.records ok.proc.decl args) (input : Ready args) (space : args.size ≤ 2^63)
    (account : Ownership.Valid m (fun a => a.frame args))
    (seen : run p cfg policy (boot ok.proc args m).1 (boot ok.proc args m).2 ticks = .ok (t,w))
    (old : (positions t).Holds key realm token xs)
    (next : run p cfg policy t w more = .ok (u,z)) (receipt : token ∈ z.memory.released.toList) :
    ¬(positions u).Holds key realm other ys := by
  intro now
  have pre := plan.prefix ok.resolved typed.arity space input seen
  obtain ⟨rfl,_⟩ := Table.Flow.identity pre.inventory (pre.schedule next).2 old now
  have whole : run p cfg policy (boot ok.proc args m).1 (boot ok.proc args m).2 (ticks++more) = .ok (u,z) := by
    rw [Interleaving.Schedule.run_append,seen]
    exact next
  have kept := (Interleaving.Hosted.stock (c := ok) (w := (boot ok.proc args m).2) typed account.capacity whole).2
  exact (unreleased (kept.valid account) now).2 receipt

end Linked

end Vive.Core.Reference.BankLifetime
