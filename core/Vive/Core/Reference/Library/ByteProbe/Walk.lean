-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteProbe.Match
import Vive.Core.Reference.Library.ByteProbe.Finish

namespace Vive.Core.Reference.Library.ByteProbe
open Machine
open WordMap.KeyForm (hash)
variable {K : Type} [WordMap.KeyForm K] {E : CheckedProc → Type}

variable {mode : Mode} (x : Input K) (c : Certificate K E mode p q)
def fee (x : Input K) (price : Nat) (y : WordMap.Pair K) :=
  if hash y.key=hash x.key then price+12 else 6
variable {price : Nat} (votes : Votes x c price)
include votes

theorem passes (i : Nat) (y : WordMap.Pair K) (row : x.table.at? i=some y) (no : ¬x.accepts y)
    (fuel : Nat) (rest : x.reaches mode p q fuel (WordMap.next x.table.width i)) :
    x.reaches mode p q (fuel+fee x price y) i := by
  intro h inc
  let cached := word (hash y.key)
  let a := x.row mode i y cached inc
  have after : x.finishes mode p (fuel+3) ⟨q,mode.pc 8,a⟩ :=
    Returns.before (rest cached (word (i.toUInt64+1))) (forward x c (WordMap.Table.inside row))
  unfold fee
  by_cases eq : hash y.key=hash x.key
  · rw [if_pos eq,show fuel+(price+12)=price+(fuel+5)+7 by omega]
    apply compare x c votes row eq
    rw [tag,if_neg no]
    let s := x.row mode i y cached inc none (word 0)
    have cmp : runOp x.r.policy s x.r.mem (.cmp .eq (.reg 11) (.lit 0))=.ok ⟨true,s,x.r.mem⟩ := by cases mode <;>rfl
    have drop : runOp x.r.policy s x.r.mem (.drop 11)=.ok ⟨true,a,x.r.mem⟩ := by
      cases mode <;>change Except.ok (Effect.mk true a (release (.word 0) x.r.mem)) = _ <;>rw [release]
    exact Returns.before after ((step (c.site 5) cmp).trans (step (c.site 7) drop))
  · rw [if_neg eq]
    have saw := inspect (h:=h) (inc:=inc) (fuel:=fuel+3) x c row
    rw [if_neg eq] at saw
    exact Returns.before after saw

theorem stop : x.reaches mode p q (price+10) x.search.cursor := by
  intro h inc
  have valid := x.valid
  have terminal : x.table.at? x.search.cursor=x.answer := valid.terminal
  cases e : x.answer with
  | none =>
    have fit := valid.cursor_fit (x.fit) x.layout.fits
    let s := x.row mode x.search.cursor none h inc
    have point : readArg s (.reg mode.index)=.ok x.search.cursor.toUInt64 := by cases mode <;>rfl
    have get := borrow x x.search.cursor fit none (terminal.trans e) point
    exact (Returns.before (vacant x c h inc e) (step (c.site 11) get)).extend (by omega)
  | some y =>
    have yes : x.accepts y := valid.accepts (terminal.trans e)
    apply compare (n:=3) x c votes (terminal.trans e) (x.agree y yes)
    rw [tag,if_pos yes]
    exact found x c _ inc y e

end Vive.Core.Reference.Library.ByteProbe
