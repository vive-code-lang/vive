-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Code

namespace Vive.Core.Reference.Library.PackedKey.BytesMatch
open Machine
variable {p : Checked} {q : CheckedProc} (c : Body q code 35)
  (x : Input) (i : Nat) (k : Stroke) (fit : x.fits) (agrees : x.agrees i)
  (next : x.agrees (i+1) → ∀ t,goal p x n ⟨q,8,row x (i+1) t⟩)
include c agrees next

private theorem compare (h : i<x.r.width) (got : x.k.data.cells[i]?=some v)
    (read_ : k.read=word v) (val : k.value=word (x.r.packet i)) :
    goal p x (n+3) ⟨q,15,row x i k⟩ := by
  let f := row x i k
  have test : runOp x.r.policy f x.r.mem (.cmp .eq (.reg 10) (.reg 8))=
      .ok ⟨v==x.r.packet i,f,x.r.mem⟩ := by unfold f row;rw [read_,val];rfl
  have sub : Returns p x.r.policy (n+2) ⟨q,if v==x.r.packet i then 18 else 16,f⟩
      x.r.mem true (out x) x.r.mem := by
    by_cases e : v=x.r.packet i
    · rw [beq_iff_eq.mpr e]
      rw [e] at got
      have inc : runOp x.r.policy f x.r.mem (.bin .add 7 (.reg 7) (.lit 1))=
          .ok ⟨true,row x (i+1) k,x.r.mem⟩ := by
        unfold row;rw [show (i+1).toUInt64=i.toUInt64+1 from UInt64.ofNat_add ..];rfl
      exact Returns.before (next (x.more agrees got) k) ((step (c.site 18) inc).trans (jump (c.site 19)))
    · rw [beq_eq_false_iff_ne.mpr e]
      exact Returns.extend (result x k {} i false (x.mismatch h got e) (c.site 16) (c.site 17)) (by omega)
  exact sub.before (step (c.site 15) test)

include fit in
theorem inspect (h : i<x.r.width) (value : k.value=word (x.r.packet i)) :
    goal p x (n+6) ⟨q,12,row x i k⟩ := by
  have lt : i<x.k.data.cells.size := by rw [x.width fit];exact h
  let v := x.k.data.cells[i]
  have got : x.k.data.cells[i]?=some v := Array.getElem?_eq_getElem lt
  let data := some x.k.data.view
  let t := {k with read:=word v}
  let a := row x i k {} data
  let b := row x i t {} data
  have loan : runOp x.r.policy (row x i k) x.r.mem (.borrow 11 0 ⟨true,[0]⟩)=.ok ⟨true,a,x.r.mem⟩ := rfl
  have read_ : runOp x.r.policy a x.r.mem (.load 10 11 (.reg 7))=.ok ⟨true,b,x.r.mem⟩ := by
    rw [OwnerKey.loadCell (xs:=x.k.data.cells) rfl rfl (Nat.lt_trans lt x.k.data.fits),got];rfl
  have drop : runOp x.r.policy b x.r.mem (.drop 11)=.ok ⟨true,row x i t,x.r.mem⟩ := by
    change Except.ok (Effect.mk true (row x i t) (release (.reference x.k.data.owner) x.r.mem)) = _
    rw [release]
  have rest := compare c x i t agrees next h got rfl value
  exact Returns.before rest ((step (c.site 12) loan).trans ((step (c.site 13) read_).trans (step (c.site 14) drop)))

end Vive.Core.Reference.Library.PackedKey.BytesMatch
