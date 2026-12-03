-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Prefix

namespace Vive.Core.Reference.Library.Bytes.Order.PrefixWorker

theorem tail (c : Certificate proc) (p : Pair) (ready : Ready p) (left : Nat)
    (remaining : i+left = p.common) (known : i ≤ p.first) (t : Probe) :
    Done k policy proc p (6*left+3) 30 i sel t := by
  induction left generalizing i t with
  | zero =>
    have size := ready.size
    have all := p.bound
    have no : IR.Cmp.lt.eval i.toUInt64 p.common.toUInt64 = false := by
      rw [cmp_lt (by omega) size,decide_eq_false (by omega)]
    exact test (c.site 30) rfl rfl no (equal c p (by omega))
  | succ n ih =>
    have size := ready.size
    have yes : IR.Cmp.lt.eval i.toUInt64 p.common.toUInt64 = true := by
      rw [cmp_lt (by omega) size,decide_eq_true (by omega)]
    let b : Block proc 31 (.reg 5) .byte 34 := ⟨c.site 31,c.site 32,c.site 33⟩
    have next (hit : i+1 ≤ p.first) (v : Probe) : Done k policy proc p (6*n+5) 34 i sel v :=
      add (n := 1) (c.site 34) ((ih (i := i+1) (by omega) hit v).before (jump (c.site 35)))
    exact test (c.site 30) rfl rfl yes
      (probe c b ready known (show i+1 ≤ p.common by omega) (cost := 6*n+5) (by omega) (fun _ => rfl) next)

abbrev last (p : Pair) := p.common-8
abbrev limit (p : Pair) := p.common-16

def lastSlot (p : Pair) (pair : Option Value) : Selectors := ⟨word (last p).toUInt64,pair⟩
def selectors (p : Pair) := lastSlot p (word (limit p).toUInt64)

/-- The final word may overlap a previous one. Its left edge lies in
    the proven prefix and its right edge is exactly the common length. -/
theorem finalWord (c : Certificate proc) (p : Pair) (ready : Ready p)
    (wide : 8 ≤ p.common) (known : last p ≤ p.first) :
    Done k policy proc p 6 27 i (lastSlot p pair) t := by
  let b : Block proc 27 (.reg 8) .word 39 := ⟨c.site 27,c.site 28,c.site 29⟩
  have fits : last p + 8 = p.common := Nat.sub_add_cancel wide
  refine probe c b ready known (show last p+8 ≤ p.common by omega) (cost := 3) (by decide)
    (fun _ => rfl) (fun hit t' => ?_)
  change last p + 8 ≤ p.first at hit
  have full := p.bound
  exact (equal c p (by omega)).extend (by decide)

private theorem extra (c : Certificate proc) (p : Pair) (ready : Ready p)
    (wide : 8 ≤ p.common) (enough : limit p ≤ i) (known : i ≤ p.first) :
    Done k policy proc p 10 23 i (selectors p) t := by
  have full := p.bound
  have size := ready.size
  have cmp : IR.Cmp.lt.eval i.toUInt64 (last p).toUInt64 = decide (i < last p) :=
    cmp_lt (by omega) (by unfold last; omega)
  by_cases trial : i < last p
  · rw [decide_eq_true trial] at cmp
    let b : Block proc 24 (.reg 5) .word 27 := ⟨c.site 24,c.site 25,c.site 26⟩
    have room : i+8 ≤ p.common := by unfold last at trial; omega
    refine test (c.site 23) rfl rfl cmp
      (probe c b ready known room (cost := 6) (by decide) (fun _ => rfl) (fun hit v => ?_))
    change i+8 ≤ p.first at hit
    exact finalWord c p ready wide (by unfold last limit at *; omega)
  · rw [decide_eq_false trial] at cmp
    have next := finalWord (k := k) (policy := policy) (i := i) (pair := word (limit p).toUInt64)
      (t := t) c p ready wide (by omega)
    exact (test (c.site 23) rfl rfl cmp next).extend (by omega)

private theorem two (c : Certificate proc) (p : Pair) (ready : Ready p)
    (room : i+16 ≤ p.common) (known : i ≤ p.first) (fuel : 3 ≤ n)
    (next : i+16 ≤ p.first → ∀ t, Done k policy proc p n 13 (i+16) (selectors p) t) :
    Done k policy proc p (n+9) 14 i (selectors p) t := by
  let fst : Block proc 14 (.reg 5) .word 17 := ⟨c.site 14,c.site 15,c.site 16⟩
  let snd : Block proc 18 (.reg 5) .word 21 := ⟨c.site 18,c.site 19,c.site 20⟩
  refine probe c fst ready known (show i+8 ≤ p.common by omega) (cost := n+6) (by omega) (fun _ => rfl) ?_
  intro h t'
  change i+8 ≤ p.first at h
  apply add (n := 8) (c.site 17)
  refine probe c snd ready h room (cost := n+2) (by omega) (fun _ => rfl) ?_
  intro hs t''
  exact add (n := 8) (c.site 21) ((next hs t'').before (jump (c.site 22)))

/-- For short spans, the unrolled pair loop advances 16 bytes per
    completed lap. The scalar worst-case budget also covers its tail. -/
theorem pairs (c : Certificate proc) (p : Pair) (ready : Ready p) (wide : 8 ≤ p.common)
    (i : Nat) (known : i ≤ p.first) (t : Probe) :
    Done k policy proc p (6*(p.common-i)+11) 13 i (selectors p) t := by
  have full := p.bound
  have size := ready.size
  have cmp : IR.Cmp.lt.eval i.toUInt64 (limit p).toUInt64 = decide (i < limit p) :=
    cmp_lt (by omega) (by unfold limit; omega)
  by_cases trial : i < limit p
  · rw [decide_eq_true trial] at cmp
    have room : i+16 ≤ p.common := by unfold limit at trial; omega
    let n := 6*(p.common-(i+16))+11
    have rest : Done k policy proc p (n+9) 14 i (selectors p) t :=
      two c p ready room known (by omega) fun seen v => pairs c p ready wide (i+16) seen v
    exact (test (c.site 13) rfl rfl cmp rest).extend (by omega)
  · rw [decide_eq_false trial] at cmp
    have rest : Done k policy proc p 10 23 i (selectors p) t := extra c p ready wide (by omega) known
    exact (test (c.site 13) rfl rfl cmp rest).extend (by omega)
termination_by p.common-i
decreasing_by omega

end Vive.Core.Reference.Library.Bytes.Order.PrefixWorker
