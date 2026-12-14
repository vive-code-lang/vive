-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectInputs
import Vive.Core.Native.ObjectC.Incoming.Signature

namespace Vive.Compiler.Rendered.ObjectArguments
open Core
open Native.ObjectC.Incoming (signature readSignature)
open C.Objects.Declarations (registry)

structure Entry (c : ObjectInputs.Certificate p l root u) (symbol : String) where
  header : C.Objects.Incoming.Header
  parsed : C.Objects.Incoming.wrapper u symbol = some header
  invokes : header.target = l.toModule.symbol root
  modes : header.pointers = c.link.image.worker.worker.params.map C.Objects.Variable.pointer
  valid : signature p.records (registry u.declarations) c.link.image.scope c.link.original.decl header
  guards : C.Objects.Public.Covers header (Native.ObjectC.inputBounds c.link.original.decl)

def readEntry (c : ObjectInputs.Certificate p l root u) (symbol : String) : Result (Entry c symbol) := do
  match parsed : C.Objects.Incoming.wrapper u symbol with
  | none => throw "unrecognized public slice wrapper"
  | some w =>
    let some sig := readSignature p.records (registry u.declarations) c.link.image.scope c.link.original.decl w
      | throw "slice parameter or worker declaration differs from the source"
    if h : w.target = l.toModule.symbol root ∧ w.pointers = c.link.image.worker.worker.params.map C.Objects.Variable.pointer then
      if ok : C.Objects.Public.Covers w (Native.ObjectC.inputBounds c.link.original.decl) then
        return ⟨w,parsed,h.1,h.2,sig.down,ok⟩
      throw "public slice preflight differs from the declared interval policy"
    else throw "wrapper invocation differs from the slice worker"

structure Artifact (p : Checked) (l : Native.Lowering) (root symbol : String) (action : Result C.Export) where
  unit : C.Export
  emitted : action = .ok unit
  worker : ObjectInputs.Certificate p l root unit.unit
  wrapper : Entry worker symbol

def readArtifact (p : Checked) (l : Native.Lowering) (root symbol : String) (action : Result C.Export) :
    Result (Artifact p l root symbol action) := do
  match action with
  | .error why => throw why
  | .ok out =>
    let worker ← ObjectInputs.inspect p l root out.unit
    return ⟨out,rfl,worker,← readEntry worker symbol⟩

structure Issued (req : Request) (p : Checked) (root : String) where
  source : Checked
  selected : Objects.specialize req p root = .ok source
  callable : Native.Callable
  prepared : req.prepare source root = .ok callable
  artifact : Artifact source callable.lowering root req.symbol (req.emit p root)

def verify (req : Request) (input : Checked) (name : String) : Result (Issued req input name) :=
  match sel : Objects.specialize req input name with
  | .error why => .error why
  | .ok g =>
    match prepare : req.prepare g name with
    | .error why => .error why
    | .ok v => do return ⟨g,sel,v,prepare,← readArtifact g v.lowering name req.symbol (req.emit input name)⟩

end Vive.Compiler.Rendered.ObjectArguments
