-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Public shared-cell operations, primitive symbols and retry policy. -/
namespace Vive.Core.Reference.Library.SharedCell

inductive Operation where
  | lock (wait : Bool)
  | unlock | close | retain | release
  deriving DecidableEq, Repr

def operation? : String → Option Operation
  | "shared_lock" => some (.lock true)
  | "shared_try_lock" => some (.lock false)
  | "shared_unlock" => some .unlock
  | "shared_close" => some .close
  | "shared_acquire" | "shared_clone" => some .retain
  | "shared_release" => some .release
  | _ => none

def Operation.symbol : Operation → String
  | .lock _ => "vv_shared_lock"
  | .unlock => "vv_shared_unlock"
  | .close => "vv_shared_close"
  | .retain => "vv_shared_acquire"
  | .release => "vv_shared_release"

def Operation.retry : Operation → Bool
  | .lock w => w
  | .unlock => true
  | _ => false

def flag (wait : Bool) : UInt64 := if wait then 1 else 0

def Operation.status (op : Operation) (ok : Bool) := match op with
  | .lock _ | .close => ok
  | _ => true

end Vive.Core.Reference.Library.SharedCell
