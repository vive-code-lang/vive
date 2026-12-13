-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Iteration.Selection

/-! A candidate ordinary expression replaces a read of a private
    recurrence cell only if they have the same affine lane at this
    instruction. The fallback label suggests the expression. -/
namespace Vive.Core.Native.ViewC.Iteration
open Group (Member)
open Ordinal (Region)
open C.Views (Block)
open C.Views.Iteration (Opening Memo)
variable {p : Checked} {texts : List String}

open C.Scalar (Expr Place)

inductive Reads (f : Member p texts) (pc : Nat) (loc : String) (i : Nat) (e : Expr) : Prop where
  | make (scope : Selected f loc pc r) (term : Group.Preheader.Term f pc false e)
      (calculated : Calculates f.worker.vars ((r.audit.rows.getD pc {}).fields.lookup ·) e form)
      (stored : r.lanes[i]? = some form)

private def reads? (f : Member p texts) (pc : Nat) (loc : String) (i : Nat) (e : Expr) : Option (PLift (Reads f pc loc i e)) := do
  let term ← Group.Preheader.term? f pc false e
  f.ordinals.get.findSome? fun r => do
    if area : Selected f loc pc r then
      let v ← calculate? f.worker.vars ((r.audit.rows.getD pc {}).fields.lookup ·) e
      if ok : r.lanes[i]? = some v.val then return ⟨.make area term.down v.property ok⟩
    none

inductive Site where
  | assign (dest : Place) (next : String)
  | packed (t : C.Views.Packed)
  | byte (t : C.Views.Transfer) (check : Option Expr)

def Site.bind (e : Expr) : Site → Block
  | .assign dst next => .assign dst e next
  | .packed t => .packed {t with index := e}
  | .byte t check => .byte check {t with index := e}

private def source : Block → Option (Expr × Site)
  | .assign dst x l => some (x,.assign dst l)
  | .packed t => some (t.index,.packed t)
  | .byte check t => some (t.index,.byte t check)
  | _ => none

inductive Alias (f : Member p texts) (pc : Nat) (loc : String) : Block → Block → Prop where
  | memo {site : Site} (ok : Reads f pc loc i expr) :
      Alias f pc loc (site.bind (C.Views.Iteration.place (i+2))) (site.bind expr)
  | high {k : UInt64} (area : Selected f loc pc r) (term : Group.Preheader.Term f pc false e)
      (index : Computes f.worker.vars ((r.audit.rows.getD pc {}).fields.lookup ·) e lane)
      (active : (r.audit.rows.getD pc {}).active || r.spec.trip.postTest)
      (span : r.spec.windows.any (fun w => decide (w.position = lane.scale k.toNat))) (pos : 0 < k.toNat) :
      Alias f pc loc (.assign dst (.literal .u64 0) next)
        (.assign dst (C.Scalar.WordExpressions.wordBinary .mulHi e (.literal .u64 k.toNat)) next)

private def high? (f : Member p texts) (pc : Nat) (loc : String) :
    (b : Block) → Option {x // Alias f pc loc b x}
  | .assign dst (.literal .u64 0) next => do
    let .step (.bin .mulHi _ (.reg i) (.lit k)) .. ← f.proc.code[pc]? | none
    let e := Expr.load (.outer (← f.worker.vars[i]?).place)
    let term ← Group.Preheader.term? f pc false e
    f.ordinals.get.findSome? fun r => do
      let row := r.audit.rows.getD pc {}
      if h : Selected f loc pc r ∧ (row.active || r.spec.trip.postTest) ∧ 0 < k.toNat then
        let lane ← compute? f.worker.vars (row.fields.lookup ·) e
        if fits : r.spec.windows.any (fun w => decide (w.position = lane.val.scale k.toNat)) then
          return ⟨_,Alias.high (dst:=dst) (next:=next) h.1 term.down lane.property h.2.1 fits h.2.2⟩
      none
  | _ => none

def alias? (f : Member p texts) (pc : Nat) (loc : String) (block : Block) :
    Option {b // Alias f pc loc block b} := do
  if let some value := high? f pc loc block then return value
  let (.load (.temp (i+2)),site) ← source block | none
  let (x,_) ← source (← f.worker.fetch (C.label pc))
  let read ← reads? f pc loc i x
  if ok : site.bind (C.Views.Iteration.place (i+2)) = block then
    return ⟨site.bind x,ok ▸ Alias.memo (site:=site) read.down⟩
  none

end Vive.Core.Native.ViewC.Iteration
