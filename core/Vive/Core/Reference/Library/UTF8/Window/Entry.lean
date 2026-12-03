-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Window.Transition

/-! The initial packed check can accept only a complete packet. A rejected
    check resumes the scalar loop with a bounded lookahead. -/
namespace Vive.Core.Reference.Library.UTF8.Window

def quick := eq fast (imm 1)
def slow : Tree Transition := .branch (lt room (imm 8))
  (.leaf (.again (imm 0) room input)) (.leaf (.again (imm 0) (imm 8) input))
def intro_ : Tree Transition := .branch (le (imm 8) room) (.branch quick (done (imm 8)) slow) slow

theorem fast_ (x : Current) : truth x quick = decide (Mask.accepts x.p.bits) := by
  change ((if Mask.accepts x.p.bits then (1:UInt64) else 0) == 1) = _
  by_cases yes : Mask.accepts x.p.bits <;> simp [yes]

private theorem slow_ (p : Packet) (s) :
    let x := Current.first p s
    assumed true x (read x slow) := by
  let x := Current.first p s
  have cond : truth x (lt room (imm 8)) ↔ p.n < 8 := by rw [lt_]; rfl
  change assumed true x (read x slow)
  simp only [slow,branch,cond,leaf]
  have restart (u : Term) (h : p.limit.toUInt64 = val x u) : assumed true x (.again (imm 0) u input) :=
    ⟨x,rfl,rfl,rfl,h,rfl,Nat.lt_add_one _⟩
  split
  · refine restart room ?_
    rw [Packet.limit,limit,Nat.min_eq_left (by omega)]; exact UInt64.ofNat_toNat
  · refine restart (imm 8) ?_
    rw [Packet.limit,limit,Nat.min_eq_right (by omega)]; rfl

theorem start (p : Packet) (s) :
    let x := Current.first p s
    assumed true x (read x intro_) := by
  let x := Current.first p s
  have cond : truth x (le (imm 8) room) ↔ 8 ≤ p.n := by rw [le_]; rfl
  change assumed true x (read x intro_)
  simp only [intro_,branch,cond,fast_,decide_eq_true_eq]
  split
  · split
    · rename_i fits ok
      change (Current.first p s).result = valid 8
      change Mask.accepts p.bits at ok
      rw [initial,Packet.result,chunk,limit,Nat.min_eq_right fits,Mask.correct ok,bounded_ok]
    · exact slow_ p s
  · exact slow_ p s

end Vive.Core.Reference.Library.UTF8.Window
