-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Product.Emission.Effect

/-! Two paired Core multiplications execute as one parsed C block. -/
namespace ViveProofs.Renderer.Product.Emission
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers (WordVal)
open Renderer.Statement (plain)
open Words.Width (rep)
variable {loc : Locations} {addr : Address} {store : Store} {a b : UInt64} {e : Emitter}

theorem Issued.steps (certificate : Issued e pair x y stmt loc)
    (site : e.proc.code[pc]? = some (.step (.bin op dst x y) yes no))
    (found : WordProducts.followedBy? e.proc op dst x y yes = some pair)
    (left : readArg slots x = .ok a) (right : readArg slots y = .ok b)
    (hx : WordVal ((State.enter [.uwide] store).lookup addr) loc.left a)
    (hy : WordVal ((State.enter [.uwide] store).lookup addr) loc.right b)
    (h : Writable store addr loc.high (rep (e.lowWords.contains pair.high)))
    (l : Writable store addr loc.low (rep (e.lowWords.contains pair.low))) :
    (∃ mid, advance graph policy ⟨e.proc,pc,slots⟩ stack m = .ok (.next ⟨e.proc,yes,mid⟩ stack m) ∧
      advance graph policy ⟨e.proc,yes,mid⟩ stack m = .ok (.next ⟨e.proc,pair.finish,results slots pair a b⟩ stack m)) ∧
    execText (plain uses stmt) addr store =
      some ⟨Vive.C.label pair.finish,loc.result store addr (e.lowWords.contains pair.high) (e.lowWords.contains pair.low) a b⟩ :=
  ⟨advances site found left right,certificate.effect hx hy h l⟩

end ViveProofs.Renderer.Product.Emission
