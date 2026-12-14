-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Suffix.Overlap

namespace Vive.Core.Reference.Library.PackedKey.Suffix
open Machine UTF8.Prefix
variable {r : Query} {p : Checked} {q : CheckedProc} (x : Area r) (h : Bound x.layout q)

def Step.merge (b : Step) (r : Query) (v : UInt64) :=
  if b.width≤r.len then UTF8.Prefix.merge r b.layout else v

include h in
private theorem pair (b : Step) (s : State) (v : UInt64) (small : r.len<8)
    (rest : ∀ s,Runs p r q x n (b.pc+9) (word (b.merge r v)) s dst) :
    Runs p r q x (n+9) b.pc (word v) s dst := by
  let a := b.put s (b.mark r s)
  let f := x.fill (word v) s
  let g := x.fill (word v) a
  let k := x.layout.slot b.offset
  have len : runOp r.policy f r.mem (.len k x.layout.src)=.ok ⟨true,g,r.mem⟩ := by
    obtain ⟨l,t⟩:=x;cases l <;> cases b <;>rfl
  have test : runOp r.policy g r.mem (.cmp .le (.lit b.width.toUInt64) (.reg k))=
      .ok ⟨decide (b.width≤r.len),g,r.mem⟩ := by
    rw [←cmp_le (a:=b.width) (b:=r.len) (by cases b <;> decide) r.sized]
    obtain ⟨l,t⟩:=x;cases l <;> cases b <;>rfl
  have next : Returns p r.policy (n+7)
      ⟨q,if decide (b.width≤r.len) then x.layout.pc (b.pc+2) else x.layout.pc (b.pc+9),g⟩
      r.mem true dst r.mem := by
    unfold Step.merge at rest
    by_cases yes : b.width≤r.len
    · rw [if_pos yes] at rest
      rw [decide_eq_true yes]
      exact overlap x h b s v yes small rest
    · rw [if_neg yes] at rest
      rw [decide_eq_false yes]
      exact Returns.extend (rest a) (by omega)
  exact next.before ((step (h.step b 0 (by decide)) len).trans (step (h.step b 1 (by decide)) test))

include h in
theorem short (s : State) (small : r.len<8) (pos : 0<r.len)
    (rest : ∀ s,Runs p r q x n 26 (word (joined r)) s dst) :
    Runs p r q x (n+19) 7 none s dst := by
  let one := field r 0 .u8
  let two := Step.half.merge r one
  have all_ : joined r=Step.full.merge r two := by unfold joined;rw [if_neg (by omega)];rfl
  rw [all_] at rest
  have wide (s : State) := pair x h .full s two small rest
  have narrow := pair x h .half s one small wide
  let f := x.fill none s
  have live : liveAt f x.layout.src= .ok (.byteView r.view) := by obtain ⟨l,t⟩:=x;cases l <;>rfl
  have byte : runOp r.policy f r.mem (.byteLoad (x.layout.slot 2) x.layout.src (.lit 0) .u8)=
      .ok ⟨true,x.fill (word one) s,r.mem⟩ := by
    rw [read r .u8 f 0 (show 1≤r.len by omega) live rfl]
    obtain ⟨l,t⟩:=x;cases l <;>rfl
  exact Returns.before narrow (step (h 7 (by decide)) byte)

end Vive.Core.Reference.Library.PackedKey.Suffix
