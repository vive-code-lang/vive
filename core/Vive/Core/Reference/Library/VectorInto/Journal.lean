-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Model

/-! Each choice selects one end. Removing the front replies from the
left and the back replies from the right recovers exactly the residual
sequence. Requests may continue even after the endpoints meet. -/
namespace Vive.Core.Reference.Library.VectorInto

abbrev Event (α : Type) := Bool × Option α

def picked (side back : Bool) (v : Option α) := if side = back then v.toList else []

def delivered (side : Bool) (events : List (Event α)) := events.flatMap fun (b,v) => picked side b v

private structure Removal (back : Bool) (c : Core.Compaction α) (out : Core.Compaction α × Option α) : Prop where
  kept : out.1.kept = c.kept
  holes : out.1.holes = c.holes+(picked false back out.2).length
  order : c.unread = picked false back out.2 ++ out.1.unread ++ (picked true back out.2).reverse
  length : out.1.unread.length = c.unread.length-1
  given : out.2.isSome = decide (0 < c.unread.length)

private theorem removal (back : Bool) (c : Core.Compaction α) : Removal back c (visit back c) := by
  obtain ⟨k,h,u,rfl⟩ := c.as_mk
  cases back
  · cases u <;> constructor <;> simp [visit,pop,picked]
  · cases last : u.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.mp last]
      constructor <;> simp [visit,pop,picked,Core.Compaction.nextBack]
    | some y =>
      obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
      constructor <;> simp [visit,pop,picked,Core.Compaction.nextBack_append]

theorem visit_kept (back : Bool) (c : Core.Compaction α) : (visit back c).1.kept = c.kept :=
  (removal back c).kept

theorem visit_length (back : Bool) (c : Core.Compaction α) : (visit back c).1.unread.length = c.unread.length - 1 :=
  (removal back c).length

structure Journal (α : Type) where
  events : List (Event α)
  final : Core.Compaction α

def walk (c : Core.Compaction α) : List Bool → Journal α
  | [] => ⟨[],c⟩
  | b::bs =>
    let (next,v) := visit b c
    let tail := walk next bs
    ⟨(b,v)::tail.events,tail.final⟩

def Journal.front (j : Journal α) := delivered false j.events
def Journal.back (j : Journal α) := delivered true j.events

structure Partition (c : Core.Compaction α) (choices : List Bool) (j : Journal α) : Prop where
  requested : j.events.map Prod.fst = choices
  kept : j.final.kept = c.kept
  holes : j.final.holes = c.holes + j.front.length
  order : c.unread = j.front ++ j.final.unread ++ j.back.reverse
  length : j.final.unread.length = c.unread.length - choices.length
  given : ∀ i event, j.events[i]? = some event → event.2.isSome = decide (i < c.unread.length)

theorem partition (c : Core.Compaction α) (choices : List Bool) : Partition c choices (walk c choices) := by
  induction choices generalizing c with
  | nil => constructor <;> simp [walk,Journal.front,Journal.back,delivered]
  | cons b bs ih =>
    let r := visit b c
    let tail := walk r.1 bs
    have single : Removal b c r := removal b c
    have rest : Partition r.1 bs tail := ih _
    change Partition c (b::bs) ⟨(b,r.2)::tail.events,tail.final⟩
    constructor
    · simp [rest.requested]
    · exact rest.kept.trans single.kept
    · change tail.final.holes = c.holes + (picked false b r.2 ++ tail.front).length
      rw [rest.holes,single.holes,List.length_append,Nat.add_assoc]
    · change c.unread = (picked false b r.2 ++ tail.front) ++ tail.final.unread ++ (picked true b r.2 ++ tail.back).reverse
      rw [single.order,rest.order,List.reverse_append]
      simp only [List.append_assoc]
    · change tail.final.unread.length = c.unread.length - (bs.length+1)
      rw [rest.length,single.length]; omega
    · intro i e got
      cases i with
      | zero => cases got; exact single.given
      | succ i =>
        have h := rest.given i e got
        rw [single.length] at h
        rw [h]
        simp only [decide_eq_decide]
        omega

theorem remaining_interval (c : Core.Compaction α) (choices : List Bool) :
    let j := walk c choices
    j.final.unread = (c.unread.drop j.front.length).take (c.unread.length-choices.length) := by
  let j := walk c choices
  have facts : Partition c choices j := partition c choices
  change j.final.unread = (c.unread.drop j.front.length).take (c.unread.length-choices.length)
  rw [←facts.length,facts.order]
  simp [List.append_assoc]

end Vive.Core.Reference.Library.VectorInto
