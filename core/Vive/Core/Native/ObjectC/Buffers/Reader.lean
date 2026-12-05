-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Buffers.Shape

namespace Vive.Core.Native.ObjectC.Buffers
open Reference.Library
open C.Resources.Factory (Leaf)
open C.Objects.Declarations (Registry)
variable [DecidableEq Instr] [DecidableEq ByteSource]

private def element (q : CheckedProc) : Option Ty :=
  match q.decl.locals.map (fun i : Slot => i.ty) with
  | [.buf ty] => some ty
  | _ => none

private def region (q : CheckedProc) :=
  match q.decl.locals.map (·.byteSource) with
  | [some (.literal b)] => some b.region
  | _ => none

private def reservation? (p : Checked) (reg : Registry) (f : Leaf) (q : CheckedProc) :
    Option (Reservation p reg f q) := do
  let ty ← element q
  let body ← body? q reserveCode 1
  let invoke := (← C.Resources.Container.Body.parse f.destructor).call
  match hit : ObjectShape.ofType p.records ty with
  | .error _ => none
  | .ok shape =>
    let repr_ ← ABI.physical reg f.element shape
    if h : q.decl.locals.map (·.ty) = [.buf ty] ∧ f.width.toNat = shape.layout.size ∧ 0 < f.width.toNat ∧
        C.Resources.Container.Body.parse f.destructor = some ⟨f.symbol,.buffer,invoke⟩ then
      return ⟨ty,shape,h.1,hit,repr_.down,h.2.1,⟨h.2.2.1,invoke,h.2.2.2⟩,body.down⟩
    none

def recognize (p : Checked) (reg : Registry) : (s : Script) → (q : CheckedProc) → Option (Spec p reg s q)
  | .capacity f,q => reservation? p reg f q
  | .pass none child,q => do
    let next ← Worker.find? p q 0 (recognize p reg child)
    let body ← body? q (passCode next.name) 0
    return ⟨next,body.down⟩
  | .pass (some g) child,q => do
    let probe ← Worker.find? p q 0 (body? · (openCode g) 1)
    let next ← Worker.find? p q 1 (recognize p reg child)
    let r ← region q
    if h : q.decl.locals.map (·.byteSource) = [some (.literal {data := g.data, region := r})] ∧ g.data.size < 2^64 ∧
        q.code.toList = gatedCode probe.name next.name then
      return ⟨probe,next,r,h.1,h.2.1,h.2.2⟩
    none

end Vive.Core.Native.ObjectC.Buffers
