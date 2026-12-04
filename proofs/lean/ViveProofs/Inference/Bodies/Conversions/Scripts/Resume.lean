-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Syntax
import ViveProofs.Inference.Bodies.Conversions.Scripts.Compose

/-! A transfer ends a block. Its continuation can
    contribute no further hints or requirements. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


def resume (dest : Targets) (c : Config) (xs : List Stmt) (previous : Bool) : Policy World (Bool × World) :=
  if previous then plain (Rule.guarded (fun _ => xs = []) (Rule.value (true,·))) else block dest c xs

theorem empty : resume dest c [] prev = plain (Rule.value (prev,·)) := by
  funext w ⟨⟨stop,v⟩,hs⟩ ds
  apply propext
  cases prev
  · change Block dest c w [] stop v hs ds ↔ _
    constructor
    · intro h; cases h; exact ⟨⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨⟨eq,rfl⟩,rfl⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact .empty
  · simp [resume,plain,Rule.guarded]

theorem cons : block dest c (a::xs) = sequence (step dest c a) (resume dest c xs) := by
  funext w ⟨⟨stop,v⟩,hs⟩ ds
  apply propext
  change Block dest c w _ stop v hs ds ↔ _
  constructor
  · intro h; cases h with
    | done pass => exact ⟨(true,v),hs,[],ds,[],pass,⟨⟨rfl,rfl,rfl⟩,rfl⟩,by simp,by simp⟩
    | next first tail => exact ⟨(false,_),_,_,_,_,first,tail,rfl,rfl⟩
  · rintro ⟨⟨b,after_⟩,_,_,_,_,one,tail,rfl,rfl⟩
    cases b with
    | false => exact .next one tail
    | true =>
      obtain ⟨⟨rfl,eq,rfl⟩,rfl⟩ := tail
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [List.append_nil,List.append_nil]
      exact .done one

private theorem transfer_iff : step dest c (.transfer t) = plain (Blocks.step c (.transfer t)) := by
  funext w ⟨⟨a,z⟩,hs⟩ ds
  apply propext
  change Step _ _ _ _ a z hs ds ↔ _
  constructor
  · intro h; cases h; exact ⟨.transfer (by assumption),rfl⟩
  · rintro ⟨h,rfl⟩
    change Blocks.Step _ _ _ a z ds at h
    cases h; exact .transfer (by assumption)

theorem transfers (ctx : Entry lang q) :
    Tracks q (world q) (step lang.target (config q) (.transfer t)) (action (.transfer t) lead) := by
  rw [transfer_iff]
  exact Tracks.lift (Blocks.transfers ctx.plain)

end ViveProofs.Inference.Bodies.Conversions.Scripts
