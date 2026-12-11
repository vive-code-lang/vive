-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.State
import Vive.Compiler.Optimization.Banks.Copy

/-! A bank copy reads a common region and writes one destination.
Cleanup exposes the projected words and releases owned resources in
the same order. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (Context state tick Rows keys)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}
variable {i pc y n d : Nat} {s t : Slots} {ls rs : Rows} {held : Standard.Local} {w : Scheduler.World}
variable {m : Hidden} {src : Nat} {off start len : Arg}

theorem copied (h : Agree m s t) (valid : Exposed m d off src start len) :
    Banks.copied s d off src start len = Banks.copied t d off src start len := by
  obtain ⟨dst,other,x,y,z⟩ := valid
  simp only [Banks.copied,slot h dst,slot h other,h.word x,h.word y,h.word z]

theorem snapshot (h : Agree m s t) (v : Option Banks.Payload) : Agree m (Banks.copySlots s d v) (Banks.copySlots t d v) := by
  cases v <;> first | exact h | exact installed h

theorem copy (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (site₁ : a.proc.code[pc]? = some (.step (.bank (.copy d off src start len)) y n))
    (site₂ : b.proc.code[pc]? = some (.step (.bank (.copy d off src start len)) y n))
    (width₁ : d < a.proc.decl.slots.length) (width₂ : src < a.proc.decl.slots.length)
    (visible : Exposed (positions p a.proc b.proc pc) d off src start len)
    (mark : Covered (positions p a.proc b.proc pc) (positions p a.proc b.proc) y n) :
    Moves p q names total cfg policy i a b pc s t held ls rs w := by
  have match_ := copied live.agree visible
  have same := Banks.keys_size live.banks
  have size₁ : s.size = ls.size := live.past.width.trans live.width.symm
  have size₂ : t.size = rs.size := live.agree.size.symm.trans (size₁.trans same)
  rw [←live.width] at width₁ width₂
  unfold Moves
  rw [Banks.copy_tick site₁ width₁ width₂ size₁,Banks.copy_tick site₂ (same ▸ width₁) (same ▸ width₂) size₂,←match_]
  cases source : Banks.copied s d off src start len with
  | none => exact .error
  | some v =>
    exact .next path (live.keep (live.past.scheduled site₁ (Banks.copied_event source))
      (live.here.taken site₂ rfl v.isSome) ((snapshot live.agree v).widen (mark.taken v.isSome))
      (Banks.copy_keys _ _) (Banks.copy_keys _ _))

private theorem width (ks : List Banks.Identity) (d : Proc) :
    (Banks.cleaned d s mem ks).rows.length = ks.length := by
  have any : Banks.Empty ks (List.range ks.length) := fun _ _ absent hit =>
    (absent (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).1)).elim
  exact (Banks.regular any).count

theorem sweep (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (site₁ : a.proc.code[pc]? = some (.step (.bank .cleanup) y n))
    (site₂ : b.proc.code[pc]? = some (.step (.bank .cleanup) y n))
    (mark : (swept b.proc.decl (positions p a.proc b.proc pc)).covered (positions p a.proc b.proc y)) :
    Moves p q names total cfg policy i a b pc s t held ls rs w := by
  obtain ⟨r,one,k₁⟩ := Banks.cleanup_tick (ls := ls) (w := w) (i := i) (p := p) (cfg := cfg) (policy := policy) (s := s) (held := held) site₁
  obtain ⟨u,two,k₂⟩ := Banks.cleanup_tick (ls := rs) (w := w) (i := i) (p := q) (cfg := cfg) (policy := policy) (s := t) (held := held) site₂
  obtain ⟨ids,mem,eq⟩ := cleanup (mem := w.memory) live.agree live.banks path.code.layout.2.2.2
  have h : r.size = ls.size := by simpa using ((congrArg List.length k₁).trans (width _ _))
  unfold Moves
  rw [one,two,mem]
  exact .next path ⟨live.past.scheduled site₁ (Banks.accounted _ w.memory s _),live.here.next site₂ (.head _),
    eq.widen mark,h.trans live.width,k₁.trans (ids.trans k₂.symm)⟩

end Vive.Compiler.Optimization.Scheduled
