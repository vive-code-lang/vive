-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Foreign.Stage
import Vive.C.Views.Provider.Program

/-! After a successful window preflight, gather the C actuals and
    supply their complete descriptors to the external ABI. Resume
    in the host's resulting heap, including on a refusing exit. -/
namespace Vive.C.Views.Foreign
open Call (Site Route)
open Program (Next Saved)
abbrev Query := Scalar.Foreign.Query Next Input Output
abbrev Effect := Scalar.Foreign.BlockEffect Next Input Output

def continueWith (h : Handler) (args : Slots) (site : Site) (routes : List Route) (w : Worker)
    (original : Slots) (stack : List Saved) (r : Output) : Next :=
  if h.valid r.words then
    .go w ⟨site.toInvocation.exit r.words.ok,Call.restore original (h.updated args r.words) routes,r.heap⟩ stack
  else .undefined

def enter (ds : List String) (site : Site) (w : Worker) (f : Frame) (ks : List Saved) : Option Query := do
  let h ← resolve ds site.symbol
  let rs ← site.routes w.vars h.params
  let args := inherit (← Call.gather w.vars f.slots f.heap rs)
  guard (h.ready args)
  return ⟨h.body.symbol,h.inputs args f.heap,continueWith h args site rs w f.slots ks⟩

def pending (ds : List String) (w : Worker) (f : Frame) : Option Site := do
  let .call site ← w.fetch f.label | none
  guard ((Program.resolve ds site.symbol).isNone)
  guard (site.rejected (lookup w.vars f.slots) == some false)
  return site

def effect (ds : List String) (w : Worker) (f : Frame) (ks : List Saved) (host := Packed.portable) : Effect :=
  match pending ds w f with
  | none => .pure (Program.advance (Program.resolve ds) w f ks host)
  | some site => match enter ds site w f ks with
    | some req => .query req
    | none => .pure .undefined

def dispatchWith (ds : List String) (host : ByteIO.Host) := Provider.dispatchFor (fun w f ks => effect ds w f ks host) host
def dispatch (ds : List String) := dispatchWith ds Packed.portable

def run (ds : List String) (svc : Service σ) (symbol : String) (args : Slots) (heap : Heap) (st : σ) (fuel : Nat)
    (host := Packed.portable) :=
  Scalar.Foreign.drive (dispatchWith ds host) svc fuel (Provider.start ds symbol args heap,st)

end Vive.C.Views.Foreign
