-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Owners

/-!
# Bank and protocol helpers in the observed C profile

FIFO sends and receives use the one-cell queue and the current
thread's peer/last-value observations. A blocking operation exposes
a wait before its next possible transition. Publication tracks the
first of up to seven tickets. Transactions retain applications even
when a delivered request loses its acknowledgement.
-/
namespace Vive.C.Service.Body

private def close (a : Active) (tx : Bool) : Active :=
  let w := a.world
  let next := if tx then {w with tx := false} else
    {w with pending := none,libraries := {w.libraries with fifo := {w.libraries.fifo with rx := false}}}
  {a with world := next,seen := {a.seen with peerClosed := false}}

private def swap (a : Active) (i j : Nat) : Option World := do
  let x ← a.frame.banks[i]?
  let y ← a.frame.banks[j]?
  let rows ← (Vive.C.Service.Banks.swap a.world.rows.toList x y).toOption
  return {a.world with rows := rows.toArray}

def Prefix.run (a : Active) (op : Prefix) : Option Active := do
  let f := a.frame
  let w := a.world
  match op with
  | .scope visible id => Objects.scope a visible id
  | .drop src => return {a with world := ← Body.drop w f src}
  | .transfer dst src => return {a with world := ← set w f dst (← get w f src)}
  | .swap i j => return {a with world := ← Body.swap a i j}
  | .save i value =>
    let row ← bankAt w f i
    let v ← eval f w value
    return {a with world := ← setBank w f i {row with saved := v::row.saved}}
  | .erase i =>
    let row ← bankAt w f i
    return {a with world := ← setBank w f i {row with saved := []}}
  | .close tx => return Body.close a tx
  | .readPublication => return {a with world := {w with libraries := {w.libraries with publication := w.first}}}
  | .commit applied =>
    let action := if applied then "finish" else "abort"
    return {a with world := {w with libraries := {w.libraries with receipt := some action}}}

private def restore (a : Active) (i dst : Nat) (yes no : String) : Option Status := do
  let row ← bankAt a.world a.frame i
  let value::saved := row.saved | return a.jump a.world no
  let w ← setBank a.world a.frame i {row with saved}
  return a.jump (← set w a.frame dst (.word value)) yes

private def send (a : Active) (wait : Bool) (e : Scalar.Expr) (y n : String) (io : Bool) : Option Status := do
  let w := a.world
  let v ← eval a.frame w e
  let q := w.libraries.fifo
  if wait && q.rx && io && w.pending.isSome then return .waiting a
  let next := {a with seen := {a.seen with peerClosed := !q.rx}}
  if !q.rx || !io || w.pending.isSome then return next.jump w n
  let fifo := {q with sent := q.sent ++ [v]}
  return next.jump {w with pending := some v,libraries := {w.libraries with fifo}} y

private def receive (a : Active) (wait : Bool) (dst : Option Nat) (y n : String) (io : Bool) : Option Status := do
  let w := a.world
  if wait && io && w.tx && w.pending.isNone then return .waiting a
  let closed := io && w.pending.isNone && !w.tx
  let next := {a with seen := {a.seen with peerClosed := closed}}
  if !io then return next.jump w n
  let some v := w.pending | return next.jump w n
  let w ← match dst with
    | some i => set w a.frame i (.word v)
    | none => some w
  let next := {next with seen := {next.seen with last := some v}}
  let fifo := {w.libraries.fifo with received := w.libraries.fifo.received + 1}
  return next.jump {w with pending := none,libraries := {w.libraries with fifo}} y

private def publish (a : Active) (value : Nat) (y n : String) : Status :=
  let w := a.world
  if w.tickets ≥ 7 then a.jump w n else
    let first := if w.tickets = 0 then some value else w.first
    a.jump {w with first,tickets := w.tickets+1} y

private def submit (a : Active) (y n : String) (deliver ack : Bool) : Status :=
  let w := a.world
  if !deliver then a.jump w n else
    let libs := {w.libraries with applied := w.libraries.applied+1}
    a.jump {w with libraries := libs} (if ack then y else n)

def react (a : Active) (yes no : String) (op : Request) : Effect (Option Status) :=
  let w := a.world
  let pick := fun (ok : Bool) => a.jump w (if ok then yes else no)
  match op with
  | .branch => .branch (some ∘ pick)
  | .restore i j => .fixed (restore a i j yes no)
  | .send wait x => .channel (send a wait x yes no)
  | .receive wait i => .channel (receive a wait i yes no)
  | .closed => .fixed (some (pick a.seen.peerClosed))
  | .last x => .fixed ((eval a.frame w x).map fun v => pick (a.seen.last == some v))
  | .publish v => .fixed (some (publish a v yes no))
  | .acquire => .fixed (some (if w.first.isSome then pick true else .waiting a))
  | .poll => .cancel (fun cancel => some (pick (!cancel)))
  | .submit => .submit (fun deliver ack => some (submit a yes no deliver ack))
  | .reconcile => .fixed (some (pick (w.libraries.applied != 0)))
  | .abandon => .fixed (some (pick true))

end Vive.C.Service.Body
