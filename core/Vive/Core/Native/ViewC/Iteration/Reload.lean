-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Iteration.Selection
import Vive.C.Views.Affine.Narrow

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

/-- A cached operand is either a recurrence cell or a base
    plus the byte distance advanced over the completed laps. -/
structure Position where
  cell : Nat
  stride : UInt64 := 0

def Position.expression (at_ : Position) :=
  let base := C.Views.Iteration.place (at_.cell+2)
  if at_.stride == 0 then base else
    .binary .add base (.binary .mul (C.Views.Iteration.place 0) (.literal .u64 at_.stride.toNat))

def Position.progress (at_ : Position) (v : Field) :=
  if at_.stride == 0 then some v else if v.fixed then v.progress at_.stride else none

/-- Private C cells hold an unsigned word. A scaled lane's
    mathematical stride can exceed the range of a signed word. -/
def Field.wrapped : Field → Field
  | .affine v => .affine {v with step := (Int64.ofInt v.step).toInt}
  | v => v

inductive Reads (f : Member p texts) (pc : Nat) (loc : String) (i : Position) (e : Expr) : Prop where
  | make (scope : Selected f loc pc r) (term : Group.Preheader.Term f pc false e)
      (calculated : Calculates f.worker.vars ((r.audit.rows.getD pc {}).fields.lookup ·) e form)
      (stored : r.lanes[i.cell]?.bind i.progress = some form.wrapped)

private def reads? (f : Member p texts) (pc : Nat) (loc : String) (i : Position) (e : Expr) : Option (PLift (Reads f pc loc i e)) := do
  let term ← Group.Preheader.term? f pc false e
  f.ordinals.get.findSome? fun r => do
    if area : Selected f loc pc r then
      let v ← calculate? f.worker.vars ((r.audit.rows.getD pc {}).fields.lookup ·) e
      if ok : r.lanes[i.cell]?.bind i.progress = some v.val.wrapped then return ⟨.make area term.down v.property ok⟩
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

inductive Scaled (f : Member p texts) (pc : Nat) (loc : String) (e : Expr) (k : UInt64) : Prop where
  | fits (area : Selected f loc pc r) (term : Group.Preheader.Term f pc false e)
      (index : Computes f.worker.vars ((r.audit.rows.getD pc {}).fields.lookup ·) e lane)
      (active : (r.audit.rows.getD pc {}).active || r.spec.trip.postTest)
      (span : r.spec.windows.any (fun w => w.boundsOffset (lane.scale k.toNat))) (pos : 0 < k.toNat)

private def scaled? (f : Member p texts) (pc : Nat) (loc : String) (i : Nat) (k : UInt64) :
    Option {e // Scaled f pc loc e k} := do
  let e := Expr.load (.outer (← f.worker.vars[i]?).place)
  let term ← Group.Preheader.term? f pc false e
  f.ordinals.get.findSome? fun r => do
    let row := r.audit.rows.getD pc {}
    if h : Selected f loc pc r ∧ (row.active || r.spec.trip.postTest) ∧ 0 < k.toNat then
      let lane ← compute? f.worker.vars (row.fields.lookup ·) e
      if fits : r.spec.windows.any (fun w => w.boundsOffset (lane.val.scale k.toNat)) then
        return ⟨e,.fits h.1 term.down lane.property h.2.1 fits h.2.2⟩
    none

inductive Alias (f : Member p texts) (pc : Nat) (loc : String) : Block → Block → Prop where
  | direct : Alias f pc loc b b
  | memo {site : Site} (ok : Reads f pc loc i expr) :
      Alias f pc loc (site.bind i.expression) (site.bind expr)
  | high (fits : Scaled f pc loc e k) :
      Alias f pc loc (.assign dst (.literal .u64 0) next)
        (.assign dst (C.Scalar.WordExpressions.wordBinary .mulHi e (.literal .u64 k.toNat)) next)
  | bound {n : UInt64} (fits : Scaled f pc loc e k) (ok : (2^64 - 1) / k.toNat ≤ n.toNat) :
      Alias f pc loc (.jump next) (.branch (.binary .le e (.literal .u64 n.toNat)) next bad)

private def fitted? (f : Member p texts) (pc : Nat) (loc : String) :
    (b : Block) → Option {x // Alias f pc loc b x}
  | .assign dst (.literal .u64 0) next => do
    let .step (.bin .mulHi _ (.reg i) (.lit k)) .. ← f.proc.code[pc]? | none
    let e ← scaled? f pc loc i k
    return ⟨_,Alias.high (dst:=dst) (next:=next) e.property⟩
  | .jump next => do
    let .step (.cmp .le (.reg i) (.lit n)) yes no ← f.proc.code[pc]? | none
    let .step (.bin .mul _ _ (.lit k)) .. ← f.proc.code[yes]? | none
    if ok : (2^64 - 1) / k.toNat ≤ n.toNat then
      let e ← scaled? f pc loc i k
      return ⟨_,Alias.bound (next:=next) (bad:=C.label no) e.property ok⟩
    none
  | _ => none

def alias? (f : Member p texts) (pc : Nat) (loc : String) (block : Block) :
    Option {b // Alias f pc loc block b} := do
  if let some value := fitted? f pc loc block then return value
  let (expr,site) ← source block
  let i : Position ← match expr with
    | .load (.temp (z+2)) => some ⟨z,0⟩
    | .binary .add (.load (.temp (z+2))) (.binary .mul (.load (.temp 0)) (.literal .u64 k)) => some ⟨z,k.toNat.toUInt64⟩
    | _ => none
  let (x,cold) ← source (← f.worker.fetch (C.label pc))
  -- A narrow fallback assignment may cache the full-width expression.
  -- The lane and primitive checks below still certify that expression.
  let x := match cold with
    | .assign dst _ => ((C.Views.Affine.Width.read f.worker.vars dst x).map (·.full f.worker.vars)).getD x
    | _ => x
  let read ← reads? f pc loc i x
  if ok : site.bind i.expression = block then
    return ⟨site.bind x,ok ▸ Alias.memo (site:=site) read.down⟩
  none

end Vive.Core.Native.ViewC.Iteration
