-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Packed.Transfers
import Vive.C.Views.Mapping.Result

/-! Portable and native preprocessor arms read and write the same
    bytes on every iteration, including a prefix ending in failure. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
variable {p : Plan} (host : C.ByteIO.Host)

private theorem element (f : Method find w p) (j m i k) :
    f.element host j m i k = f.element Packed.portable j m i k := by
  have eq : p.commit host j m i k = p.commit Packed.portable j m i k := by
    funext v
    simp only [Plan.commit,Plan.save,Packed.writes host]
  simp only [Method.element,Plan.load,Packed.reads host,eq]

private theorem uniform (f : Method find w p) (j k i n st) :
    f.walk host j k i n st = f.walk Packed.portable j k i n st := by
  induction n generalizing i st with
  | zero => rfl
  | succ n ih => simp only [Method.walk,element host,ih]

private theorem fields (p : Plan) (j i m n) :
    p.fields host j i m n = p.fields Packed.portable j i m n := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih => simp only [Plan.fields,Plan.load,Plan.save,Packed.reads host,Packed.writes host,ih]

private theorem direct (f : Method find w p) (j r op m) :
    f.direct host j r op m = f.direct Packed.portable j r op m := by
  simp only [Method.direct,Shortcut.perform,fields host]

theorem independent (p : Plan) (find j w f) : p.finish find host j w f = p.finish find Packed.portable j w f := by
  simp only [Plan.finish,uniform host,direct host]

end ViveProofs.Renderer.Views.Mapping
