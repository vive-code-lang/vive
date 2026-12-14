-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Suffix.Short
import Vive.Core.Reference.Library.PackedKey.Suffix.Wide

/-! From an unaligned byte count, produce the final padded packet.
    Earlier registers remain unchanged. -/
namespace Vive.Core.Reference.Library.PackedKey.Suffix
open Machine UTF8.Prefix
variable {r : Query} {p : Checked} {q : CheckedProc} (x : Area r) (h : Bound x.layout q)

include h in
theorem reads (tail : r.len%8≠0)
    (rest : ∀ s,Runs p r q x n 29 (word (r.packet (r.len/8))) s dst) :
    Runs p r q x (n+25) 0 none {} dst := by
  let c : State := {count:=word (r.len%8).toUInt64}
  let s := {c with size:=word r.len.toUInt64}
  let f (v : State) := x.fill none v
  let d := x.layout.slot
  have copy : runOp r.policy (f {}) r.mem (.set (d 3) (.reg (d 0)))=.ok ⟨true,f c,r.mem⟩ := by
    obtain ⟨l,t⟩:=x;cases l <;>rfl
  have len : runOp r.policy (f c) r.mem (.len (d 4) x.layout.src)=.ok ⟨true,f s,r.mem⟩ := by
    obtain ⟨l,t⟩:=x;cases l <;>rfl
  have test : runOp r.policy (f s) r.mem (.cmp .le (.lit 8) (.reg (d 4)))=
      .ok ⟨decide (8≤r.len),f s,r.mem⟩ := by
    rw [←cmp_le (a:=8) (b:=r.len) (by decide) r.sized]
    obtain ⟨l,t⟩:=x;cases l <;>rfl
  have align (s : State) := pad x h s tail rest
  have next : Returns p r.policy (n+22)
      ⟨q,if decide (8≤r.len) then x.layout.pc 3 else x.layout.pc 7,f s⟩ r.mem true dst r.mem := by
    by_cases many : 8≤r.len
    · rw [decide_eq_true many]
      exact Returns.extend (long x h s many align) (by omega)
    · rw [decide_eq_false many]
      exact short x h s (by omega) (by omega) align
  exact next.before ((step (h 0 (by decide)) copy).trans
    ((step (h 1 (by decide)) len).trans (step (h 2 (by decide)) test)))

end Vive.Core.Reference.Library.PackedKey.Suffix
