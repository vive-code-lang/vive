-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Workers.Frame

/-! Decode the words supplied by the parsed C caller and run the selected physical provider. A single call determines the resulting heap, primitive events, status and staged writes. The host journal of a caller identifies the exact operation that advanced the runtime state. -/
namespace Vive.C.Sync.Workers

open Callback.Workers (Cell Return)
open Atomic (Request State Allocator Outcome)

def unpack (xs : Values) : Core.Reference.Slots :=
  (xs.map fun x => x.word?.map Core.Reference.Value.word).toArray

def pack (xs : Core.Reference.Slots) : Values :=
  xs.toList.map fun x => match x with | some (.word n) => .word n | _ => .vacant

def service (text : String) (alloc : Allocator) (h : State) (symbol : String)
    (params : List Callback.Workers.Mode) (xs : Values) : Option (Return UInt64 Views.Descriptor × State) := do
  let req ← Atomic.decode symbol (unpack xs) (alloc h)
  guard (params == modes req.op)
  let out ← Atomic.run text h.heap req
  return (⟨.ofBool out.reply.ok,pack (req.raw out.reply.output)⟩,h.next out)

def host (text : String) (alloc : Allocator) (h : State) : Callback.Workers.Host UInt64 Views.Descriptor :=
  fun sym params xs => (service text alloc h sym params xs).map Prod.fst

theorem raw_args (r : Role) : unpack (issue r id x y z none) = (r.request x y z alloc).args := by
  cases r <;> rename_i op <;> cases op <;> rfl

theorem raw_return (r : Role) : pack ((r.request x y z alloc).raw v) = issue r id x y z v := by
  cases r <;> rename_i op <;> cases op <;> cases v <;> rfl

theorem posted {r : Role} {h : State} {alloc : Allocator}
    (ran : Atomic.run text h.heap (r.request x y z (alloc h)) = some out) :
    service text alloc h r.primitive.symbol (modes r.primitive) (issue r id x y z none) =
      some ((response r id x y z out.reply.ok out.reply.output).returned,h.next out) := by
  have d := Atomic.Request.decoded (r.request x y z (alloc h)) r.allocation
  rw [r.operation] at d
  simp [service,raw_args (alloc := alloc h),d,ran,r.operation,raw_return,response,guard,pure]

end Vive.C.Sync.Workers
