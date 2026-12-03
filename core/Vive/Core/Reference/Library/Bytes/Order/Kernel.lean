-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Loops

/-! Dispatch of the common-length worker to an initial word, paired
    probes, an overlapping last word, or a byte tail. -/
namespace Vive.Core.Reference.Library.Bytes.Order.PrefixWorker
open Machine

private theorem beginPair (c : Certificate proc) (p : Pair) (long : 8 ≤ last p) (t : Probe) :
    run k policy proc p.memory (n+1) 12 (work p 8 (lastSlot p none) t) =
      run k policy proc p.memory n 13 (work p 8 (selectors p) t) := by
  have sub : (limit p).toUInt64 = IR.Bin.sub.eval (last p).toUInt64 8 := by
    change (p.common-16).toUInt64 = (last p).toUInt64 - (8:Nat).toUInt64
    rw [word_sub long]; rfl
  exact step (ok := true) (c.site 12) (by unfold selectors; rw [sub]; rfl)

private theorem short (c : Certificate proc) (p : Pair) (ready : Ready p)
    (wide : 8 ≤ p.common) (known : 8 ≤ p.first) (t : Probe) :
    Done k policy proc p (6*(p.common-8)+14) 10 8 {} t := by
  have sub : (last p).toUInt64 = IR.Bin.sub.eval p.common.toUInt64 8 := (word_sub wide).symm
  have size := ready.size
  have cmp : IR.Cmp.le.eval (last p).toUInt64 8 = decide (last p ≤ 8) :=
    cmp_le (b := 8) (by unfold last; omega) (by decide)
  have rest : Done k policy proc p (6*(p.common-8)+13) 11 8 (lastSlot p none) t := by
    by_cases small : last p ≤ 8
    · rw [decide_eq_true small] at cmp
      have f : Done k policy proc p 6 27 8 (lastSlot p none) t := finalWord c p ready wide (by omega)
      exact (test (c.site 11) rfl rfl cmp f).extend (by omega)
    · rw [decide_eq_false small] at cmp
      exact test (c.site 11) rfl rfl cmp ((pairs c p ready wide 8 known t).before (beginPair c p (by omega) t))
  exact rest.before (step (ok := true) (c.site 10) (by unfold lastSlot; rw [sub]; rfl))

private theorem firstWord (c : Certificate proc) (p : Pair) (ready : Ready p) (wide : 8 ≤ p.common) (t : Probe) :
    Done k policy proc p (6*(p.common-8)+19) 5 0 {} t := by
  let b : Block proc 5 (.lit 0) .word 8 := ⟨c.site 5,c.site 6,c.site 7⟩
  refine probe c b ready (j := 0) (by omega) wide (cost := 6*(p.common-8)+16) (by omega) (fun _ => rfl) ?_
  intro seen t'
  change 8 ≤ p.first at seen
  have cmp : IR.Cmp.le.eval 136 p.common.toUInt64 = decide (136 ≤ p.common) := cmp_le (a := 136) (by decide) ready.size
  have dispatch : Done k policy proc p (6*(p.common-8)+15) 9 8 {} t' := by
    by_cases long : 136 ≤ p.common
    · rw [decide_eq_true long] at cmp
      have stop := tail (k := k) (policy := policy) (sel := {}) c p ready (p.common-8) (by omega) seen t'
      exact (test (c.site 9) rfl rfl cmp stop).extend (by omega)
    · rw [decide_eq_false long] at cmp
      exact test (c.site 9) rfl rfl cmp (short c p ready wide seen t')
  exact dispatch.before (step (ok := true) (c.site 8) rfl)

private theorem start (c : Certificate proc) (p : Pair) (ready : Ready p) :
    Done k policy proc p (6*p.common+4) 4 0 {} {} := by
  have cmp : IR.Cmp.lt.eval p.common.toUInt64 8 = decide (p.common < 8) := cmp_lt (b := 8) ready.size (by decide)
  by_cases small : p.common < 8
  · rw [decide_eq_true small] at cmp
    exact test (c.site 4) rfl rfl cmp (tail c p ready p.common (by omega) (by omega) {})
  · rw [decide_eq_false small] at cmp
    have next := firstWord (k := k) (policy := policy) c p ready (by omega) {}
    exact (test (c.site 4) rfl rfl cmp next).extend (by omega)

private theorem setup (c : Certificate proc) (p : Pair) (ready : Ready p) :
    exec k policy (n+4) (frame proc (args p)) [] p.memory = run k policy proc p.memory n 4 (work p 0 {} {}) := by
  let a : Slots := #[view p.left,view p.right,none,word p.common.toUInt64,none,none,none,none,none,none]
  let b := a.set! 4 (word p.common.toUInt64)
  have test : IR.Cmp.eq.eval p.common.toUInt64 p.common.toUInt64 = true := by simp [IR.Cmp.eval]
  rw [frame,entry_vacant_locals c.vacant]
  calc
    _ = run k policy proc p.memory (n+3) 1 a := step (ok := true) (c.site 0) (by unfold a; rw [← ready.left]; rfl)
    _ = run k policy proc p.memory (n+2) 2 b := step (ok := true) (c.site 1) (by unfold b; rw [← ready.right]; rfl)
    _ = run k policy proc p.memory (n+1) 3 b := step (ok := true) (c.site 2) (by rw [← test]; rfl)
    _ = _ := step (ok := true) (c.site 3) rfl

/-- For equal-length views, the compiled worker terminates with the
    order of the first different byte. All backing memory stays fixed. -/
theorem Certificate.compares (c : Certificate proc) (p : Pair) (ready : Ready p) :
    Returns k policy (budget p) (frame proc (args p)) p.memory true (outputs p p.prefixOrder) p.memory :=
  (start c p ready).before (setup c p ready)

theorem Ready.cut (p : Pair) (h : p.Sized) : Ready p.cut := by
  refine ⟨p.cut_common.symm,p.cut_common.symm,?_⟩
  rw [Pair.cut_common]
  exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) h.1

end Vive.Core.Reference.Library.Bytes.Order.PrefixWorker
