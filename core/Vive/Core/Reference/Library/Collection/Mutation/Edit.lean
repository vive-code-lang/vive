-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Storage

/-! Storage edits are partial operations on owner values. A successful
    result specifies the revised backing and the displaced item. -/
namespace Vive.Core.Reference.Library.Collection

namespace Mutation
inductive Edit where
  | write | occupy | vacate | shift | push | pop | replace | swap
  | openCursor | closeCursor | next | nextBack | refill | lastKept | sliceItem
  deriving DecidableEq

def Edit.space : Edit → Form
  | .write => .owner | .occupy | .vacate | .shift => .sparse
  | .push | .pop | .replace | .swap | .openCursor => .buffer
  | .closeCursor | .next | .nextBack | .refill | .lastKept => .compact
  | .sliceItem => .slice
def Edit.shared : Edit → Bool | .lastKept | .sliceItem => true | _ => false
def form : Value → Option Form
  | .owner .. => some .owner | .indexed .. => some .sparse | .buffer .. => some .buffer
  | .slice .. => some .slice | .compact .. => some .compact | .span .. => some .span | .byteView .. => some .bytes
  | _ => none

structure Update where
  ok : Bool
  table : Value
  item : Value := .word 0
def keep (a : Value) := Update.mk false a (.word 0)
def return_ (a : Value) (item := Value.word 0) := Update.mk true a item
def Edit.perform (kind : Edit) (table : Value) (i : Nat) (item : Value) : Update :=
  match kind,table,item with
  | .write,.owner id ws,.word v =>
    if i≥ws.size then keep table else return_ (.owner id (ws.set! i v))
  | .occupy,.indexed count rows,t =>
    match rows[i]? with
    | some none => return_ (.indexed (count+1) (rows.set! i t))
    | _ => keep table
  | .vacate,.indexed count rows,_ =>
    match rows[i]?.join with
    | some v => return_ (.indexed (count-1) (rows.set! i none)) v
    | none => keep table
  | .shift,.indexed count rows,.word j =>
    match rows[i]?.join, rows[j.toNat]? with
    | some v, some none => return_ (.indexed count ((rows.set! i none).set! j.toNat v))
    | _,_ => keep table
  | .push,.buffer n xs,v =>
    if xs.size≥n then keep table else return_ (.buffer n (xs.push v))
  | .pop,.buffer n xs,_ =>
    match xs.back? with
    | some v => return_ (.buffer n xs.pop) v
    | none => keep table
  | .replace,.buffer n xs,v =>
    match IndexedBuffer.exchange xs i v with
    | some (ys,old) => return_ (.buffer n ys) old
    | none => keep table
  | .swap,.buffer n xs,.word j =>
    match IndexedBuffer.swap xs i j.toNat with
    | some ys => return_ (.buffer n ys)
    | none => keep table
  | .openCursor,.buffer cap xs,_ => ⟨!(i>xs.size),table,.compact cap (.startAt xs i)⟩
  | .closeCursor,.compact cap c,_ => ⟨c.close.isSome,table,.buffer cap c.finish⟩
  | .next,.compact cap c,_ =>
    match c.next with
    | some (x,tail) => return_ (.compact cap tail) x
    | none => keep table
  | .nextBack,.compact cap c,_ =>
    match c.nextBack with
    | some (x,tail) => return_ (.compact cap tail) x
    | none => keep table
  | .refill,.compact cap c,item =>
    match c.keep item with
    | some tail => return_ (.compact cap tail)
    | none => keep table
  | .lastKept,.compact _ c,_ =>
    match c.kept.back? with
    | some x => return_ table x
    | none => keep table
  | .sliceItem,.slice vs lo hi,_ =>
    match (vs.toSubarray lo hi)[i]? with
    | some x => return_ table x
    | none => keep table
  | _,_,_ => keep table

theorem Edit.preserves (k : Edit) (v : Value) (i : Nat) (s : Value) :
    form (k.perform v i s).table=form v := by
  simp only [Edit.perform]
  split <;> (try split) <;> rfl
@[simp] theorem raw {f : Form} (d : Store f) : form (Store.raw d)=some f.erased := by cases f <;> rfl
end Mutation

end Vive.Core.Reference.Library.Collection
