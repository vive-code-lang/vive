-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Code

namespace Vive.Core.Reference.Library.PackedKey.BytesMatch
open Machine
variable {p : Checked} {q : CheckedProc} (x : Input) (k : Stroke)
def last (x : Input) : End := {rem_:=word x.r.rem.toUInt64,length:=word x.r.len.toUInt64}
def stored (x : Input) (z : Suffix.State) : End := {last x with extra:=z,value:=word (x.r.packet x.r.group)}

private theorem select (c : Body q code 39) (width : x.r.width=x.r.group+1)
    (fits : x.fits) (agrees : x.agrees x.r.group) (a : End)
    (e : x.k.data.cells[x.r.group]?=some v) (cell : a.read=word v) (pkt : a.value=word (x.r.packet x.r.group)) :
    goal p x 3 ⟨q,57,row x x.r.group k a⟩ := by
  let f := row x x.r.group k a
  have cmp : runOp x.r.policy f x.r.mem (.cmp .eq (.reg 37) (.reg 16))=
      .ok ⟨v==x.r.packet x.r.group,f,x.r.mem⟩ := by unfold f row;rw [cell,pkt];rfl
  have next : Returns p x.r.policy 2 ⟨q,if v==x.r.packet x.r.group then 60 else 58,f⟩ x.r.mem true (out x) x.r.mem := by
    by_cases h : v=x.r.packet x.r.group
    · rw [beq_iff_eq.mpr h]
      rw [h] at e
      exact result x k a _ (x.hit fits (width.symm ▸ x.more agrees e)) (c.site 60) (c.site 61)
    · rw [beq_eq_false_iff_ne.mpr h]
      exact result x k a _ (x.mismatch (by omega) e h) (c.site 58) (c.site 59)
  exact next.before (step (c.site 57) cmp)

theorem readLast (z : Suffix.State) (c : Body q code 39) (width : x.r.width=x.r.group+1)
    (fits : x.fits) (agrees : x.agrees x.r.group) :
    goal p x 8 ⟨q,52,row x x.r.group k (stored x z)⟩ := by
  have inside : x.r.group<x.k.data.cells.size := by rw [x.width fits];omega
  let v := x.k.data.cells[x.r.group]
  have got : x.k.data.cells[x.r.group]?=some v := Array.getElem?_eq_getElem inside
  let a := stored x z
  let b := {a with loan:=some x.k.data.view}
  let d := {b with len:=word x.r.len.toUInt64}
  let e := {d with group:=word x.r.group.toUInt64,rest:=word x.r.rem.toUInt64}
  let f := {e with read:=word v}
  let g := {f with loan:=none}
  let at_ (u : End) := row x x.r.group k u
  have borrow : runOp x.r.policy (at_ a) x.r.mem (.borrow 38 0 ⟨true,[0]⟩)=.ok ⟨true,at_ b,x.r.mem⟩ := rfl
  have len : runOp x.r.policy (at_ b) x.r.mem (.len 39 1)=.ok ⟨true,at_ d,x.r.mem⟩ := rfl
  have size : runOp x.r.policy (at_ d) x.r.mem (.divmod 40 41 (.reg 39) (.lit 8))=.ok ⟨true,at_ e,x.r.mem⟩ := by
    unfold e;rw [←x.r.div,←x.r.mod];rfl
  have read_ : runOp x.r.policy (at_ e) x.r.mem (.load 37 38 (.reg 40))=.ok ⟨true,at_ f,x.r.mem⟩ := by
    rw [OwnerKey.loadCell (xs:=x.k.data.cells) rfl rfl x.r.small,got];rfl
  have drop : runOp x.r.policy (at_ f) x.r.mem (.drop 38)=.ok ⟨true,at_ g,x.r.mem⟩ := by
    change Except.ok (Effect.mk true (at_ g) (release (.reference x.k.data.owner) x.r.mem)) = _
    rw [release]
  have tail_ := select (p:=p) x k c width fits agrees g got rfl rfl
  exact Returns.before tail_ ((step (c.site 52) borrow).trans ((step (c.site 53) len).trans
    ((step (c.site 54) size).trans ((step (c.site 55) read_).trans (step (c.site 56) drop)))))

end Vive.Core.Reference.Library.PackedKey.BytesMatch
