-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Storage

/-! Storage edits are partial operations on owner values. A successful
    result specifies the revised backing and the displaced item. -/
namespace Vive.Core.Reference.Library.Collection

namespace Mutation
inductive Edit where
  | write | occupy | vacate | push | pop | replace | swap
  deriving DecidableEq

def Edit.space : Edit → Form
  | .write => .owner | .occupy | .vacate => .sparse | .push | .pop | .replace | .swap => .buffer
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
  | _,_,_ => keep table

theorem Edit.preserves (k : Edit) (v : Value) (i : Nat) (s : Value) :
    form (k.perform v i s).table=form v := by
  simp only [Edit.perform]
  split <;> (try split) <;> rfl
@[simp] theorem raw {f : Form} (d : Store f) : form (Store.raw d)=some f.erased := by cases f <;> rfl
end Mutation

end Vive.Core.Reference.Library.Collection
