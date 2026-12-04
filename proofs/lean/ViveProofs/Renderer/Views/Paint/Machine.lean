-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Paint.Rows
import ViveProofs.Renderer.Views.Counted.Machine

/-! Simulate the library call through the already checked fallback.
    Intermediate slot updates stay in the projected state. On the
    final test that projection equals the physical publication. -/
namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint
open C.Views.Counted (operand constant bump)

variable {get : Program.Resolver} {w : C.Views.Worker} {c : Cursor} {f state : Frame}

theorem ordinary (track : Tracked w c f state) : Program.advance get w state ks = Program.ordinary get w state ks := by
  obtain ⟨r,i,h,rfl⟩ := track
  have line : w.fetch (shadow r i c f).label = some (r.row c.job.plan c.phase).block := h.shape c.phase
  rw [Program.advance,line]
  cases r.row c.job.plan c.phase <;> rfl

private theorem updated (lt : x.toNat < (y:UInt64).toNat) : ((x:UInt64)+1).toNat ≤ y.toNat := by
  have := y.toNat_lt
  rw [UInt64.toNat_add,show (1:UInt64).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  omega

theorem advance (track : Tracked w c f state) : CountedLoop.Follows (Program.advance get w state ks) (Program.paint w f c ks) := by
  obtain ⟨r,i,h,rfl⟩ := track
  have row : w.fetch (shadow r i c f).label = some (r.row c.job.plan c.phase).block := h.shape c.phase
  rw [CountedLoop.project row]
  rcases c with ⟨j,x,stage⟩
  have path : r.shape j.plan w := h.shape
  have capture : Captures j w.vars f.slots i := h.input
  have within : x.toNat ≤ j.stop.toNat := h.span
  change CountedLoop.Follows (CountedLoop.next w ks ((r.row j.plan stage).block.eval w.vars (slot f.slots i x) f.heap)) _
  cases stage with
  | test =>
    rw [capture.test]
    by_cases e : x = j.stop
    · subst x
      have put : j.publish w.vars f.slots = some (slot f.slots i j.stop) := storeSlot capture.index capture.live
      simp [Program.paint,Cursor.next,put,CountedLoop.next]
      exact .same
    · have lt : x.toNat < j.stop.toNat := by
        have ne : x.toNat ≠ j.stop.toNat := by rwa [ne_eq,UInt64.toNat_inj]
        omega
      simp only [if_pos lt,Program.paint,Cursor.next,if_neg e]
      exact .painting ⟨r,i,⟨path,capture,within,fun _ => lt⟩,rfl⟩
  | store =>
    have lt : x.toNat < j.stop.toNat := h.active (.inl rfl)
    rw [capture.store r lt]
    simp only [Program.paint,Cursor.next]
    cases j.write f.heap x
    · exact .same
    · exact .painting ⟨r,i,⟨path,capture,within,fun _ => lt⟩,rfl⟩
  | increment =>
    have lt : x.toNat < j.stop.toNat := h.active (.inr rfl)
    rw [capture.increment]
    exact .painting ⟨r,i,⟨path,capture,updated lt,by simp⟩,rfl⟩
  | latch =>
    exact .painting ⟨r,i,⟨path,capture,within,by simp⟩,rfl⟩

theorem opening (pick : p.open? w.vars s = some none ∨
    ∃ j, p.open? w.vars s = some (some j) ∧ Tracked w j.begin ⟨loc,s,m⟩ ⟨p.fallback,s,m⟩) :
    CountedLoop.Follows (Program.ordinary get w ⟨(p:Plan).fallback,s,m⟩ ks)
      (Program.openPaint get w ⟨loc,s,m⟩ ks Packed.portable p) := by
  unfold Program.openPaint
  rcases pick with skip | ⟨j,got,act⟩
  · rw [skip]; exact .same
  · rw [got,←ordinary act]; exact advance act

end ViveProofs.Renderer.Views.Paint
