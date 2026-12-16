-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Storage
import Vive.Core.Reference.Typing.Cursor

/-! The retained and pending elements of a compaction cursor satisfy their type throughout either traversal order. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

variable {g : Env}
open FrameOccupancy.Composition (layout)

theorem Valid.cursor (kind : ty = .compact t) (items : ∀ v ∈ c.contents, Valid rs t v) : Valid rs ty (.compact cap c) := by
  rw [kind]; exact .mk True.intro (.cursor items)

private theorem State.readCursor (h : State g s) (kind : g.ty i = .compact t) (read : readCompact s i = .ok (n,c)) :
    ∀ v ∈ c.contents, Valid g.records t v := by
  obtain ⟨_,live,done⟩ := Result.bind_ok read
  have contents := (h.read live).children
  rw [kind,layout] at contents
  cases contents with
  | plain => contradiction
  | cursor items => cases done; exact items

theorem State.compact (h : State g s) (shape : Shape g op) (raw : runOp policy s m op = .ok out)
    (kind : FrameOccupancy.Composition.family op = .cursor) : Values g.records g.slots out.slots := by
  cases op <;> try contradiction
  all_goals
    simp only [Shape] at shape
    obtain ⟨⟨cap,c⟩,read,next⟩ := Result.bind_ok raw
    try dsimp only at next
  case compactNext | compactNextBack =>
    split at next <;> try (cases next; exact h.values)
    rename_i item after moved
    cases next
    have perm : (item :: after.contents).Perm c.contents := by
      first
      | exact Compaction.next_perm _ _ _ moved
      | rw [←(Compaction.nextBack_contents _ _ _ moved).1]; simpa using List.perm_append_comm (l₁:=[item]) (l₂:=after.contents)
    have all (v) (hit : v ∈ item :: after.contents) := h.readCursor shape read v (perm.subset hit)
    exact (h.values.put (.cursor shape (fun _ mem => all _ (.tail _ mem)))).put (all _ (.head _))
  case compactKeep =>
    obtain ⟨item,source,done⟩ := Result.bind_ok next
    split at done <;> try (cases done; exact h.values)
    rename_i updated kept
    cases done
    apply (h.values.put (.cursor shape ?_)).clear
    intro x hit
    rcases List.mem_cons.mp ((Compaction.keep_perm _ _ _ kept).subset hit) with rfl | earlier
    · exact h.read source
    exact h.readCursor shape read _ earlier
  all_goals
    obtain ⟨type_,dest⟩ := shape
    split at type_ <;> try contradiction
  all_goals
    rename_i t ty
    rw [ty] at dest
    have target := (Option.some.inj dest).symm
  case compactOpen =>
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    try dsimp only at done
    split at done <;> cases done <;> try exact h.values
    apply (h.values.clear _).put
    apply Valid.cursor target
    simpa [Compaction.startAt_contents,All] using h.buffer ty read
  case compactClose =>
    split at next <;> try (cases next; exact h.values)
    rename_i xs finished
    cases next
    have eq : xs.toList = c.contents := by
      unfold Compaction.close at finished
      split at finished <;> cases finished; simp [Compaction.finish]
    apply (h.values.clear _).put
    apply All.buffer _ ty
    simpa [←eq,All] using h.readCursor target read
  all_goals
    split at next <;> try (cases next; exact h.values)
    rename_i last chosen
    cases next
    apply h.values.put
    rw [target]
    have mem : last ∈ c.contents := List.mem_append_left _ (Array.mem_toList.mpr (Array.mem_of_getElem? chosen))
    obtain ⟨_,live,done⟩ := Result.bind_ok read
    have contents := (h.read live).children
    rw [ty,layout] at contents
    cases contents <;> try contradiction
    try
      rename_i item
      cases item.children <;> try contradiction
    rename_i items
    cases done
    exact .ref (items _ mem)

end ViveProofs.Execution.Domains
