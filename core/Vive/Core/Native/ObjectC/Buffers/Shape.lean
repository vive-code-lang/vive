-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Buffers.Policy
import Vive.C.Resources.Factory.Evaluation
import Vive.Core.Native.ObjectC.Physical
import Vive.Core.Reference.Library.Call

namespace Vive.Core.Native.ObjectC.Buffers
open Reference.Library
open C.Resources.Factory (Leaf Gate)
open C.Objects.Declarations (Registry)

abbrev Script := C.Resources.Factory.Program

def reserveCode : List Instr :=
  [.step (.init 2 (.reg 0)) 1 4,.step (.capacity 1 2) 2 2,.step (.drop 2) 3 3,.ret true,.ret false]

def openCode (g : Gate) : List Instr :=
  [.step (.object (.view 1 0 (.lit g.first) (.lit g.count) ⟨⟨1,1,[]⟩,.fromBytes⟩)) 3 2,
   .ret true,.ret false,.step (.endLoans [1]) 4 4,.jump 1]

def passCode (next : String) : List Instr := [.step (.call next [] [0,1] []) 1 2,.ret true,.ret false]

def gatedCode (gate_ next : String) : List Instr :=
  [.step (.call gate_ [] [2] []) 1 3,.step (.call next [] [0,1] []) 2 3,.ret true,.ret false]

structure Reservation (p : Checked) (reg : Registry) (f : Leaf) (q : CheckedProc) where
  ty : Ty
  shape : ObjectShape
  declared : q.decl.locals.map (·.ty) = [.buf ty]
  compiled : ObjectShape.ofType p.records ty = .ok shape
  represented : ABI.Physical reg f.element shape
  stride : f.width.toNat = shape.layout.size
  linked : (C.Resources.Factory.Program.capacity f).representable
  body : Body q reserveCode 1

structure Forward (p : Checked) (next : CheckedProc → Type) (q : CheckedProc) where
  worker : Worker p next
  body : Body q (passCode worker.name) 0

structure Guarded (p : Checked) (next : CheckedProc → Type) (g : Gate) (q : CheckedProc) where
  probe : Worker p fun r => PLift (Body r (openCode g) 1)
  worker : Worker p next
  region : Nat
  literal : q.decl.locals.map (·.byteSource) = [some (.literal {data := g.data, region})]
  extent : g.data.size < 2^64
  same : q.code.toList = gatedCode probe.name worker.name

/-- The reservation instruction, its typed element and its release
    match at the end of an arbitrary chain of ordinary checked calls.
    Each optional guard opens an octet view of an initialized literal. -/
def Spec (p : Checked) (reg : Registry) : Script → CheckedProc → Type
  | .capacity f => Reservation p reg f
  | .pass none child => Forward p (Spec p reg child)
  | .pass (some g) child => Guarded p (Spec p reg child) g

theorem linked (spec : Spec p reg code q) : code.representable := by
  induction code generalizing q with
  | capacity _ => exact spec.linked
  | pass guard_ child ih =>
    cases guard_ with
    | none => exact ⟨by simp,ih spec.worker.cert⟩
    | some g => exact ⟨by simpa using spec.extent,ih spec.worker.cert⟩

end Vive.Core.Native.ObjectC.Buffers
