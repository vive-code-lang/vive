-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Preheader.Schedule
import ViveProofs.Renderer.Views.Preheader.Helpers
import ViveProofs.Renderer.Views.Group.Order

/-! A successful branch initializes the lap count and establishes
    every affine byte window for the full mathematical trip. The
    C comparisons and spans read the frame at the preheader. -/
namespace ViveProofs.Renderer.Views.Preheader
open Vive Vive.C.Views Vive.C.Views.Preheader

open C.Scalar (Expr Lookup)
open C.Scalar.Ordered (Count)
open Workers (WordVal)
variable {n : Count} {x y k : UInt64} {s : C.Views.Preheader.Span} {get : Lookup}

theorem every_true {pred : α → Option Bool} {xs : List α} (ok : every pred xs = some true) :
    ∀ t ∈ xs, pred t = some true := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    obtain ⟨b,first,rest⟩ := Option.bind_eq_some.mp ok
    cases b
    · simp at rest
    · exact List.forall_mem_cons.mpr ⟨first,ih rest⟩

structure Entered (g : Guard) (get : Lookup) (k : UInt64) : Prop where
  before : ∀ e ∈ g.before, test (local_ get none) e = some true
  measured : count standard (local_ get none) g.count = some (some k)
  after : ∀ t ∈ g.after, clause standard (local_ get (some k)) k t = some true

theorem entered {g : Guard} (ok : g.eval standard get = some (some k)) : Entered g get k := by
  obtain ⟨b,prefix_,rest⟩ := Option.bind_eq_some.mp ok
  cases b
  · simp at rest
  · obtain ⟨c,measured,after⟩ := Option.bind_eq_some.mp rest
    cases c
    · simp at after
    · obtain ⟨go,checked,finish⟩ := Option.bind_eq_some.mp after
      cases go
      · simp at finish
      · cases Option.some.inj (Option.some.inj finish)
        exact ⟨every_true prefix_,measured,every_true checked⟩

theorem chosen {d : C.Views.Preheader.Dispatch} (ne : d.yes ≠ d.no) (yes : d.choose get = some d.yes) :
    ∃ k, Entered d.toGuard get k := by
  obtain ⟨t,run_,edge⟩ := Option.map_eq_some.mp yes
  cases t
  · exact False.elim (ne edge.symm)
  · exact ⟨_,entered run_⟩

theorem count_exact (a : WordVal get (schedule n).start x) (b : WordVal get (schedule n).limit y)
    (nz : (schedule n).params.step ≠ 0) (run_ : count standard get n = some (some k)) :
    (trip (schedule n).params).count? x.toNat y.toNat = some k.toNat := by
  cases n with
  | inline hi lo =>
    have e := integer (Group.estimate_value b a)
    change value get (C.Scalar.Ordered.distance hi lo) = _ at e
    simp only [count,e,Option.map_some,Option.some.injEq] at run_
    rw [Core.Loops.Trip.unit_count _ rfl rfl rfl rfl (UInt64.toNat_lt x) (UInt64.toNat_lt y)]
    rw [←Option.some.inj (Option.some.inj run_)]
    split
    · next lt => rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt))]
    · next ge => simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt ge)]
  | runtime start stop params =>
    change WordVal get start x at a
    change WordVal get stop y at b
    let r := C.Scalar.Ordered.Trips.result x y params
    have shape : Renderer.Ordered.Trips.Describes params (trip params) := ⟨rfl,rfl,rfl,rfl⟩
    apply (Renderer.Ordered.Trips.result_iff shape nz).mp
    simp only [count,integer a,integer b,standard,bind,Option.bind] at run_
    change (if r.admitted then r.value.bind (fun v => some (some v)) else some none) = _ at run_
    split at run_
    · rename_i accepted
      obtain ⟨v,read,done⟩ := Option.bind_eq_some.mp run_
      cases Option.some.inj (Option.some.inj done)
      change C.Scalar.Ordered.Trips.admitted r = _
      simp [C.Scalar.Ordered.Trips.admitted,accepted,read]
    · cases run_

theorem window_exact (extent : value get s.extent = some x) (base : value get s.base = some y)
    (run_ : clause standard get k (.window s) = some true) : s.range.fits y.toNat k.toNat x.toNat := by
  let args : C.Scalar.Ordered.Span.Arguments := ⟨k,x,s.width,y,s.subtractBase,s.scale,s.subtractOffset,s.offset,s.down,s.step⟩
  have shape : Renderer.Ordered.Span.Describes args s.range := ⟨rfl,rfl,rfl,rfl⟩
  have ok : args.accepts := by simpa [clause,standard,C.Views.Preheader.Span.args,extent,base,args] using run_
  rcases shape.accepts.mp ok with empty | ⟨_,fitted⟩
  · change k = 0 at empty
    simp [empty,Core.Loops.Span.fits]
  · exact fitted

end ViveProofs.Renderer.Views.Preheader
