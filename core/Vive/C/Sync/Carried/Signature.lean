-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Code
import Vive.Core.Reference.Library.SharedCell.Protocol

/-! The public role selects a payload position and an ordered C
parameter frame. An opaque payload occupies one logical cell even
when it is itself a buffer descriptor. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Shape Mode)
open Core.Reference.Library.SharedCell (Operation operation?)

inductive Role
  | create | call (op : Operation)
  deriving DecidableEq, Repr

def role (sym : String) := if sym == "shared_new" then some Role.create else (operation? sym).map Role.call

def Role.payload : Role → Option Nat
  | .create => some 0
  | .call (.lock _) => some 2
  | .call .unlock | .call .close => some 1
  | _ => none

def Role.symbol : Role → String
  | .create => "vv_shared_new"
  | .call op => op.symbol

structure TypeInfo where
  name : String
  size : UInt64
  deriving DecidableEq, Hashable, Repr

def desc := Shape.whole "vv_buffer"
def TypeInfo.shape (ty : TypeInfo) := if ty.name == "uint64_t" then Shape.word else .whole ty.name

def isHandle : Mode → Bool | ⟨.record _ 1,true⟩ => true | _ => false
def isGuard : Mode → Bool
  | ⟨.aggregate _ [.word,.whole "vv_buffer"],true⟩ => true
  | _ => false

def params (ty : TypeInfo) (r : Role) (ms : List Mode) :=
  let item := Mode.mk ty.shape true
  match r,ms with
  | .create,[v,k,h] => v == item && isHandle k && isHandle h
  | .call (.lock _),[h,g,v] => isHandle h && isGuard g && v == item
  | .call .unlock,[g,v,h] => isGuard g && v == item && isHandle h
  | .call .close,[h,v] => isHandle h && v == item
  | .call .retain,[a,b] => isHandle a && isHandle b
  | .call .release,[a] => isHandle a
  | _,_ => false

end Vive.C.Sync.Carried
