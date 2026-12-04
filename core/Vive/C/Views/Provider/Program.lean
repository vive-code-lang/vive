-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Program
import Vive.C.Scalar.Foreign.Service

/-!
# Synchronous word providers in a byte worker

A call that does not name an ordinary worker can resolve to a
parsed word adapter in the same unit. Its parameter cells read
the caller objects named by the actuals. A pointer can designate
an uninitialized object. A value argument must be initialized.
The adapter captures its ordered arguments, stages the response,
then restores addressed objects at the status continuation.
-/
namespace Vive.C.Views.Provider
open Scalar.Foreign (Handler Query BlockEffect Service)
open Call (Route Site)
open Program (Next Saved)

def parameters (h : Handler) : Vars :=
  h.params.map fun v => ⟨v.name,⟨.word,v.pointer⟩,false,none⟩

def loaded (slots : Slots) (routes : List Route) :=
  ∀ r ∈ routes, r.window.isNone ∧ (r.writes ∨ (readWord slots r.slot).isSome)

instance : Decidable (loaded slots routes) := by unfold loaded; infer_instance

def cell (slots : Slots) (r : Route) : Scalar.Cell :=
  ⟨.u64,(readWord slots r.slot).map (fun x => (x.toNat : Int)),true⟩

def cells (slots : Slots) (routes : List Route) : Scalar.Store := fun i => routes[i]?.map (cell slots)

def values (n : Nat) (store : Scalar.Store) : Slots :=
  Array.ofFn (n := n) fun i => (Scalar.Foreign.read store i.val).map Value.word

def finish (site : Site) (w : Worker) (f : Frame) (ks : List Saved) (routes : List Route) (ok : Bool) : Option Scalar.Store → Next
  | none => .undefined
  | some out => .go w ⟨site.toInvocation.exit ok, Call.restore f.slots (values routes.length out) routes, f.heap⟩ ks

def enter (texts : List String) (site : Site) (w : Worker) (f : Frame) (ks : List Saved) : Option (Query Next) := do
  let h ← Scalar.Foreign.resolve texts site.symbol
  let rs ← site.routes w.vars (parameters h)
  guard (loaded f.slots rs)
  let req ← h.request (cells f.slots rs)
  return ⟨req.symbol,req.arguments,fun reply => finish site w f ks rs reply.ok (req.release reply)⟩

def pending (ds : List String) (w : Worker) (label : String) : Option Site := do
  let .call site ← w.fetch label | none
  guard (site.preflight.isNone && (Program.resolve ds site.symbol).isNone)
  return site

def effect (ds : List String) (w : Worker) (f : Frame) (ks : List Saved) (host := Packed.portable) : BlockEffect Next :=
  match pending ds w f.label with
  | none => .pure (Program.advance (Program.resolve ds) w f ks host)
  | some site => match enter ds site w f ks with
    | some req => .query req
    | none => .pure .undefined

abbrev Offer (A R : Type) := Worker → Frame → List Saved → Scalar.Foreign.BlockEffect Next A R

def dispatchFor (send : Offer A R) (host : ByteIO.Host) : Scalar.Foreign.Dispatch Next A R
  | .go w f ks => some (send w f ks)
  | .inside w f c ks => some (.pure (Program.inside w f c ks host))
  | .comparing w f c ks => some (.pure (Program.scan w f c ks host))
  | .delayed f next n => some (.pure (Program.pause f next n))
  | .painting w f c ks => some (.pure (Program.paint w f c ks))
  | .writing w f low n dst ks => some (.pure (Program.last w f low n dst ks))
  | .stop .. | .undefined => none

def dispatchWith (ds : List String) (host : ByteIO.Host) := dispatchFor (fun w f ks => effect ds w f ks host) host

def dispatch (ds : List String) := dispatchWith ds Packed.portable

def start (ds : List String) (symbol : String) (args : Slots) (heap : Heap) : Next :=
  let find := Program.resolve ds
  match (find symbol).bind fun fn => Program.select find fn args with
  | none => .undefined
  | some w => .go w (initial w args heap) []

def run (ds : List String) (svc : Service σ) (symbol : String) (args : Slots) (heap : Heap) (st : σ) (fuel : Nat)
    (host := Packed.portable) :=
  Scalar.Foreign.drive (dispatchWith ds host) svc fuel (start ds symbol args heap,st)

end Vive.C.Views.Provider
