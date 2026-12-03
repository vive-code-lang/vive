-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Program

namespace Vive.C.Objects.Group
open Machine (Code Slots Frame Status Bases extents)

variable {resolve : Resolver}

private theorem updated (ok : Status.keeps m out) : Status.keeps m (update w ks out).visible := by
  cases out <;> cases ks <;> exact ok

theorem performed {f : Frame} {resolver : String → Option W} :
    Status.keeps f.heap (perform code resolver base w f ks stmt).visible := by
  cases stmt with
  | none => exact trivial
  | some s =>
    cases s with
    | atom b =>
      apply updated
      cases h : b.eval (code w).worker.vars f.slots f.heap base with
      | none => exact trivial
      | some v => exact Machine.keepsBlock b h
    | local_ b =>
      change Status.keeps f.heap (((b.eval (code w).worker.vars f.slots (ks.map Saved.slots) base f.heap).map (Next.go w · ks)).getD Next.undefined).visible
      cases h : b.eval (code w).worker.vars f.slots (ks.map Saved.slots) base f.heap with
      | none => exact trivial
      | some v => exact congrArg extents (b.heap h)
    | call site =>
      change Status.keeps f.heap ((invoke code resolver w f.slots f.heap ks site).getD Next.undefined).visible
      cases called : invoke code resolver w f.slots f.heap ks site with
      | none => exact trivial
      | some v =>
        obtain ⟨_,_,tail⟩ := Option.bind_eq_some.mp called
        obtain ⟨_,_,args⟩ := Option.bind_eq_some.mp tail
        obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp args
        cases done; rfl

theorem invariant {f : Frame} : Status.keeps f.heap (step resolve base w f ks).visible := performed

private theorem changeExtents (eq : extents m' = extents m) (h : Status.keeps m' out) : Status.keeps m out := by
  cases out <;> first | exact trivial | exact Eq.trans h eq

theorem shape {v : Next} (ok : Status.keeps m v.visible) (fuel : Nat) :
    Status.keeps m (walk resolve base fuel v).visible := by
  induction fuel generalizing v with
  | zero => exact ok
  | succ k ih =>
    cases v with
    | returned | undefined => exact ok
    | go w f ks => exact ih (changeExtents ok (invariant (resolve := resolve) (base := base) (w := w) (ks := ks)))

theorem widths (done : run u sym base fuel s m = .returned flag out last) : extents last = extents m := by
  have init : Status.keeps m (start (Machine.Index.prepare u).resolve sym s m).visible := by
    unfold start begin_; split <;> first | exact trivial | rfl
  have ok : Status.keeps m (run u sym base fuel s m) := shape init fuel
  rwa [done] at ok

end Vive.C.Objects.Group
