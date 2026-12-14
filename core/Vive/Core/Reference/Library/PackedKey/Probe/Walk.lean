-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Probe.Match
import Vive.Core.Reference.Library.PackedKey.Probe.Finish

namespace Vive.Core.Reference.Library.PackedKey.Probe
open ContentKey Machine OwnerMap
variable {mode : Mode} (x : Input) (c : Certificate mode p q)
include c

private theorem pass_ (i : Nat) (y : Pair) (row : x.table.at? i=some y) (no : ¬same y.key x.key)
    (fuel : Nat) (rest : x.reaches mode p q fuel (WordMap.next x.table.width i)) :
    x.reaches mode p q (fuel+Path.fee x.key (c.price x) y) i := by
  intro h inc
  let hash := word (digest y.key)
  let a := x.row mode i y hash inc
  have after : x.finishes mode p (fuel+3) ⟨q,mode.pc 8,a⟩ :=
    Returns.before (rest hash (word (i.toUInt64+1))) (forward x c (WordMap.Table.inside row))
  unfold Path.fee
  by_cases eq : digest y.key=digest x.key
  · rw [if_pos eq,show fuel+(c.price x+12)=c.price x+(fuel+5)+7 by omega]
    apply compare x c row eq
    rw [tag,if_neg no]
    let s := x.row mode i y hash inc none (word 0)
    have cmp : runOp x.r.policy s x.r.mem (.cmp .eq (.reg 11) (.lit 0))=.ok ⟨true,s,x.r.mem⟩ := by cases mode <;>rfl
    have drop : runOp x.r.policy s x.r.mem (.drop 11)=.ok ⟨true,a,x.r.mem⟩ := by
      cases mode <;>change Except.ok (Effect.mk true a (release (.word 0) x.r.mem)) = _ <;>rw [release]
    exact Returns.before after ((step (c.site 5) cmp).trans (step (c.site 7) drop))
  · rw [if_neg eq]
    have saw := inspect (h:=h) (inc:=inc) (fuel:=fuel+3) x c row
    rw [if_neg eq] at saw
    exact Returns.before after saw

private theorem stop : x.reaches mode p q (c.price x+10) x.search.cursor := by
  intro h inc
  have valid := x.valid.search x.key
  have terminal : x.table.at? x.search.cursor=x.answer := valid.terminal
  cases e : x.answer with
  | none =>
    have fit := valid.cursor_fit (OwnerMap.home_fit x.table.width x.key) x.valid.layout.fits
    let s := x.row mode x.search.cursor none h inc
    have point : readArg s (.reg mode.index)=.ok x.search.cursor.toUInt64 := by cases mode <;>rfl
    have get := borrow x x.search.cursor fit none (terminal.trans e) point
    exact (Returns.before (vacant x c h inc e) (step (c.site 11) get)).extend (by omega)
  | some y =>
    have yes := ((x.live y).mp e).2
    apply compare (n:=3) x c (terminal.trans e) (same_hash yes)
    rw [tag,if_pos yes]
    exact found x c _ inc y e

def Certificate.walkCost (c : Certificate mode p q) (x : Input) :=
  c.price x+10+Path.spent x.table x.key (c.price x) x.search.depth

theorem walk : x.reaches mode p q (c.walkCost x) x.search.origin :=
  Path.walk (go:=x.reaches mode p q) (k:=x.key) x.valid (c.price x) (pass_ x c) (stop x c)

end Vive.Core.Reference.Library.PackedKey.Probe
