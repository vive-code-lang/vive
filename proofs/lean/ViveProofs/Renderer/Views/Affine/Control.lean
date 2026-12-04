-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Affine.Rows

/-! Reconstruct the header and latch labels of the residual loop.
    The exit test is consumed after the last completed lap. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine C.Views.Program
open Workers (WordVal)
variable {w : Worker} {s base : Slots} {heap : Heap} {find : Resolver} {ks : List Saved} {p : Loop}

private theorem loadCount {a : Limit} (h : a.get vars s = some n) : WordVal (lookup vars s) a.term n := by
  cases a with
  | number k => cases h; exact Mapping.literal _
  | slot k =>
    obtain ⟨key,found,read⟩ := Option.bind_eq_some.mp h
    exact cell found read

variable (c : Check find w p) (ok : Active p.toGuard w.vars base n)
variable (keep : Stable p.toGuard w.vars base s) (idx : readWord s c.slot = some i)
include c ok keep idx

private theorem decision (ctrl : picks p w pos label) :
    Passage find Packed.portable 1 (.go w ⟨pos,s,heap⟩ ks)
      (.go w ⟨if i.toNat < n.toNat then label else p.exit,s,heap⟩ ks) := by
  have a := asWord (cell c.cursor idx)
  have b := asWord (loadCount (keep.count.trans ok.size))
  unfold picks at ctrl
  cases eq : w.fetch pos <;> simp [eq] at ctrl
  rcases ctrl with yes|no
  · rw [yes] at eq
    refine .step (Mapping.localRow eq (by simp)) ?_
    have test_ : C.Views.test (lookup w.vars s) (.binary .lt (Counted.operand p.cursor) p.count.term) = some (decide (i<n)) := condition (a.lt b)
    rw [Mapping.decision eq,test_]
    simp only [Option.elim_some,decide_eq_true_eq,UInt64.lt_iff_toNat_lt]
    exact .done
  · rw [no] at eq
    refine .step (Mapping.localRow eq (by simp)) ?_
    have test_ : C.Views.test (lookup w.vars s) (.binary .le p.count.term (Counted.operand p.cursor)) = some (decide (n≤i)) := condition (b.le a)
    rw [Mapping.decision eq,test_]
    simp only [Option.elim_some,decide_eq_true_eq,UInt64.le_iff_toNat_le,←Nat.not_lt,ite_not]
    exact .done

omit c ok keep idx in
def head (r : Route find w p) (fuel : Nat) := if r.pre ∨ fuel ≠ 0 then p.fallback else p.exit

theorem before (lt : i.toNat < n.toNat) :
    Passage find Packed.portable c.route.pre.toNat (.go w ⟨p.fallback,s,heap⟩ ks) (.go w ⟨c.route.entry,s,heap⟩ ks) := by
  have flow := c.flow
  cases e : c.route.pre <;> simp [Route.shape,e] at flow
  · rw [flow.1]; exact .done
  · simpa [lt] using decision (heap:=heap) (ks:=ks) c ok keep idx flow.1

theorem final_ (eq : i.toNat = n.toNat) :
    Passage find Packed.portable c.route.pre.toNat (.go w ⟨head c.route 0,s,heap⟩ ks) (.go w ⟨p.exit,s,heap⟩ ks) := by
  have flow := c.flow
  cases e : c.route.pre <;> simp [Route.shape,e] at flow <;> simp [head,e]
  · exact .done
  · simpa [eq] using decision (heap:=heap) (ks:=ks) c ok keep idx flow.1

theorem after (eq : i.toNat + rem = n.toNat) :
    Passage find Packed.portable (!c.route.pre).toNat (.go w ⟨c.route.code.last,s,heap⟩ ks)
      (.go w ⟨head c.route rem,s,heap⟩ ks) := by
  have flow := c.flow
  cases e : c.route.pre <;> simp [Route.shape,e] at flow
  · have test_ := decision (heap:=heap) (ks:=ks) c ok keep idx flow.2.1
    have cond_ : (i.toNat < n.toNat) = (rem ≠ 0) := propext (by omega)
    simp only [cond_] at test_
    simpa [head,e,flow.1] using test_
  · simp only [head,e,true_or,ite_true]
    rw [flow.2]
    exact .done

end ViveProofs.Renderer.Views.Affine
