-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Route

/-!
A register update establishes its own fact and preserves the facts about every other slot. The numeric operands and view premises then follow by reading these exact slots.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open Vive.Core.Reference.Ambient.Region
variable {d : Plan} {ctx : Point d} {s : Slots} {facts : Facts}

theorem keep (h : Holds ctx s facts) (bound : sub ⊆ facts) : Holds ctx s sub :=
  fun a ha => h a (bound ha)

theorem put {dst : Nat × Atom} (h : Holds ctx s facts) (inside : dst.1 < s.size) :
    Holds ctx (s.set! dst.1 (dst.2.eval ctx)) (facts.put dst) := by
  intro pair used
  rcases List.mem_cons.mp used with rfl|old
  · simp [inside]
  · have ⟨hit,ne⟩ := List.mem_filter.mp old
    simp only [bne_iff_ne] at ne
    simp [ne,Ne.symm ne,h _ hit]

theorem live (h : s[i]? = some (some x)) : liveAt s i = .ok x := by simp [liveAt,h]

theorem word (h : s[i]? = some (some (.word x))) : readArg s (.reg i) = .ok x := by
  simp [readArg,live h,bind,Except.bind,pure,Except.pure]

theorem byteView (h : s[i]? = some (some (.byteView x))) : readByteView s i = .ok x := by
  simp [readByteView,live h,bind,Except.bind,pure,Except.pure]

theorem typed (h : s[i]? = some (some (.fp p x))) : readFloat s p i = .ok x := by
  simp [readFloat,live h,bind,Except.bind,pure,Except.pure]

theorem operand (has : Holds ctx s (Vive.Core.Reference.Ambient.Region.integer a)) : readArg s a = .ok (ctx.x.word a) := by
  cases a with
  | lit => rfl
  | reg i => exact word (has (i,.word i) (.head _))

theorem one {tag : Atom} (has : Holds ctx s [(i,tag)]) : s[i]? = some (tag.eval ctx) := has (i,tag) (.head _)

end ViveProofs.Arithmetic.Ambient.Region
