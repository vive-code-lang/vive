-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Ambient.Service

/-! After a successful call-site preflight, choose the numerical
    handler by its C symbol. Numerical replies carry the original
    byte backing through both exits. Other calls follow the
    existing borrowed-provider dispatch. -/
namespace Vive.C.Views.Ambient
open Floating.Ambient (Handler)
open Scalar (Store)

open Call (Site Route)
open Program (Next Saved)

def restore (h : Handler) (site : Site) (routes : List Route) (w : Worker) (f : Frame) (ks : List Saved)
    (ok : Bool) (result : Store) : Next :=
  .go w ⟨site.toInvocation.exit ok,Call.restore f.slots (values h result) routes,f.heap⟩ ks

def continuation (h : Handler) (site : Site) (routes : List Route) (w : Worker) (f : Frame) (ks : List Saved) : Output → Next
  | .numeric ok ret => restore h site routes w f ks ok ret
  | .external _ => .undefined

def enter (h : Handler) (site : Site) (w : Worker) (f : Frame) (ks : List Saved) : Option Query := do
  let rs ← site.routes w.vars (parameters h)
  let args ← Call.gather w.vars f.slots f.heap rs
  return ⟨site.symbol,.numeric h (cells h args),continuation h site rs w f ks⟩

def numerical (ds : List String) (w : Worker) (f : Frame) : Option (Site × Handler) := do
  let site ← Foreign.pending ds w f
  return (site,← Floating.Ambient.resolve ds site.symbol)

def effect (ds : List String) (w : Worker) (f : Frame) (ks : List Saved) (host := Packed.portable) : Effect :=
  match numerical ds w f with
  | none => provider (Foreign.effect ds w f ks host)
  | some (site,h) => match enter h site w f ks with
    | some q => .query q
    | none => .pure .undefined

end Vive.C.Views.Ambient
