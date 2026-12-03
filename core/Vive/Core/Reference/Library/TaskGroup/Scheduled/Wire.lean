-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Recovery.Journal

/-! Recognize the raw synchronization requests made by
    the task methods. Each recognized request is tied
    to its canonical ABI operands and received slots. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Dialogue (Exchange)

def requested (op : SharedCell.Operation) (key : UInt64) (value : Value) (ok : Bool) (slots : Slots) : Exchange :=
  ⟨.external op.symbol,op.raw key value false,ok,slots⟩

inductive Notice : Exchange → Type where
  | acquire (key : UInt64) (ok : Bool) (slots : Slots) : Notice (requested (.lock true) key (.word 0) ok slots)
  | unlock (key : UInt64) (value : Value) (ok : Bool) (slots : Slots) : Notice (requested .unlock key value ok slots)
  | retain (key : UInt64) (ok : Bool) (slots : Slots) : Notice (requested .retain key (.word 0) ok slots)
  | release (key : UInt64) (ok : Bool) (slots : Slots) : Notice (requested .release key (.word 0) ok slots)
  | read (key : UInt64) (ok : Bool) (slots : Slots) : Notice ⟨.external "vv_atomic_load",#[word key,none],ok,slots⟩
  | atomic (event : Cancellation.Event) (issued : Cancellation.Emitted x event) : Notice x

def notice? : (x : Exchange) → Option (Notice x)
  | ⟨.external "vv_shared_lock",#[some (.word id_),some (.word 1),none],ok,slots⟩ => some (.acquire id_ ok slots)
  | ⟨.external "vv_shared_unlock",#[some (.word id_),some (.buffer 1 #[value])],ok,slots⟩ => some (.unlock id_ value ok slots)
  | ⟨.external "vv_shared_acquire",#[some (.word id_)],ok,slots⟩ => some (.retain id_ ok slots)
  | ⟨.external "vv_shared_release",#[some (.word id_)],ok,slots⟩ => some (.release id_ ok slots)
  | ⟨.external "vv_atomic_load",#[some (.word id_),none],ok,slots⟩ => some (.read id_ ok slots)
  | ⟨.external "vv_atomic_store",#[some (.word id_),some (.word 1)],_,_⟩ => some (.atomic (.set id_) .set)
  | ⟨.external "vv_atomic_clone",#[some (.word id_)],_,_⟩ => some (.atomic (.cloned id_) .cloned)
  | ⟨.external "vv_atomic_release",#[some (.word id_)],_,_⟩ => some (.atomic (.released id_) .released)
  | _ => none

end Vive.Core.Reference.Library.TaskGroup.Scheduled
