-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Workers.Observation
import Vive.C.Sync.Runtime.Service

/-! One of the public synchronization methods invoked by a scheduled client. The checked script expands its typed wrappers down to the single external atomic primitive. The input and output profiles identify all slots, including the key of each clone and the consumed handle on release. -/
namespace Vive.C.Sync.Scheduled

open Core.Reference.Library
open Dialogue (Cell Cells wordAt Replies Script)
open Workers (Role)

def atom (d i : Nat) : Cell := .object (.tuple [.word (.ref (d,i))])

def params (op : Atomic.Op) (d : Nat) (x output : Cell) : Cells :=
  match op with
  | .create | .load => #[x,output]
  | .clone | .release => #[x]
  | .store => #[x,wordAt d 1]
  | .modify _ => #[x,wordAt d 1,output]
  | .compare => #[x,wordAt d 1,wordAt d 2,output]

def inputs : Role → Cells
  | .token op => op.inputs
  | .atomic .create => #[wordAt 0 0,.vacant]
  | .atomic .clone => #[atom 0 0,.vacant]
  | .atomic op => params op 0 (atom 0 0) .vacant

def values : Atomic.Op → Bool → Cells
  | .create,b => #[wordAt 1 0,if b then atom 0 1 else .vacant]
  | .clone,_ => #[atom 1 0,atom 1 0]
  | .release,_ => #[.vacant]
  | .load,_ => #[atom 1 0,wordAt 0 1]
  | .store,_ => #[atom 1 0,wordAt 1 1]
  | .modify _,_ => #[atom 1 0,wordAt 1 1,wordAt 0 2]
  | .compare,_ => #[atom 1 0,wordAt 1 1,wordAt 1 2,wordAt 0 3]

def script : Role → Script
  | .token op => op.script
  | .atomic op => .call (.external op.symbol) (params op 0 (wordAt 0 0) .vacant)
      op.profile (.done true (values op true)) (.done (op != .create) (values op false))

abbrev Checked (role : Role) (p : Core.Checked) (q : Core.CheckedProc) := Dialogue.CheckedScript p q (inputs role) (script role)

end Vive.C.Sync.Scheduled
