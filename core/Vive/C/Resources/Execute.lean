-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Plan
import Vive.C.Resources.Payload

/-! Execute an ordered destruction program on the physical value.
An owner drop clears its descriptor and records its previous
pointer and payload before descending into the next field. -/
namespace Vive.C.Resources

open Mapped.Owners (Buffer Ledger Helpers)

abbrev Trace := List Buffer

def reverse (visit : Payload → Option (Payload × Trace)) : List Payload → Option (List Payload × Trace)
  | [] => some ([],[])
  | h :: rest => do
    let (xs,trail) ← reverse visit rest
    let (x,last_) ← visit h
    return (x :: xs,trail ++ last_)

def Plan.run : Plan → Payload → Option (Payload × Trace)
  | .done,v => some (v,[])
  | .owner,.owner b => some (.owner .empty,[b])
  | .owner,_ => none
  | .then_ p q,v => do
    let (next,a) ← p.run v
    let (out,b) ← q.run next
    return (out,a ++ b)
  | .member i p,v => do
    let xs ← v.unpack
    let (w,log) ← p.run (← xs[i]?)
    return (Payload.pack (xs.set i w),log)
  | .array n p,v => do
    let xs ← v.unpack
    guard (xs.length = n)
    let (out,log) ← reverse (fun x => p.run x) xs
    return (Payload.pack out,log)

def Trace.replay (api : Helpers) (l : Ledger) (xs : Trace) : Option Ledger :=
  xs.foldlM (fun old b => do
    let (empty,book) ← api.drop old b
    guard (empty = .empty)
    return book) l

def Plan.execute (api : Helpers) (p : Plan) (v : Payload) (before : Ledger) :=
  (p.run v).bind fun (cleared,log) => (Trace.replay api before log).map (cleared,·)

end Vive.C.Resources
