-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectWorkers
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Native.ObjectC.Buffers.Reader
import Vive.C.Resources.Factory.Public

namespace Vive.Compiler.Rendered.BufferFactories
open Core
open Native.ObjectC.Buffers (Spec Script recognize)

structure Certificate (source : Checked) (root symbol : String) (u : C.TranslationUnit) where
  original : CheckedProc
  selected : source.findProc? root = some original
  ordinary : original.decl.nativeLeaf.isSome = false
  signature : ObjectWorkers.signature original.decl = [(.word,true),(.word,false)]
  script : Script
  parsed : C.Resources.Factory.read u symbol = some script
  linked : Spec source (C.Objects.Declarations.registry u.declarations) script original

def inspect (source : Checked) (root symbol : String) (u : C.TranslationUnit) :
    Option (Certificate source root symbol u) := do
  match sel : source.findProc? root with
  | none => none
  | some q =>
    if h : q.decl.nativeLeaf.isSome = false ∧ ObjectWorkers.signature q.decl = [(.word,true),(.word,false)] then
      match hit : C.Resources.Factory.read u symbol with
      | none => none
      | some s => return ⟨q,sel,h.1,h.2,s,hit,← recognize source (C.Objects.Declarations.registry u.declarations) s q⟩
    none

structure Emission (source : Checked) (l : Native.Lowering) (root : String) where
  compiled : Emitted l
  certificate : Certificate source root (l.toModule.symbol root) compiled.unit

def verifyWorker (source : Checked) (l : Native.Lowering) (root : String) : Option (Emission source l root) := do
  let code ← (Emitted.read l).toOption
  return ⟨code,← inspect source root (l.toModule.symbol root) code.unit⟩

structure Export (source : Checked) (root symbol : String) (u : C.TranslationUnit) where
  adapter : C.Scalar.Adapter
  definition : C.Resources.Factory.wrapper u symbol = some adapter
  scalar : C.Resources.Factory.ScalarCall adapter
  worker : Certificate source root adapter.target u

def export? (source : Checked) (root symbol : String) (u : C.TranslationUnit) : Option (Export source root symbol u) :=
  match hit : C.Resources.Factory.wrapper u symbol with
  | none => none
  | some a => do
    if h : C.Resources.Factory.ScalarCall a then return ⟨a,hit,h,← inspect source root a.target u⟩
    none

structure Artifact (source : Checked) (root symbol : String) (action : Result C.Export) where
  product : C.Export
  emitted : action = .ok product
  publicCall : Export source root symbol product.unit

def readArtifact (source : Checked) (root symbol : String) (action : Result C.Export) :
    Option (Artifact source root symbol action) :=
  match action with
  | .error _ => none
  | .ok product => do return ⟨product,rfl,← export? source root symbol product.unit⟩

structure Issued (req : Request) (p : Checked) (name : String) where
  source : Checked
  selected : Objects.specialize req p name = .ok source
  artifact : Artifact source name req.symbol (req.emit p name)

def verify (req : Request) (p : Checked) (name : String) : Option (Issued req p name) :=
  match sel : Objects.specialize req p name with
  | .error _ => none
  | .ok source => do return ⟨source,sel,← readArtifact source name req.symbol (req.emit p name)⟩

end Vive.Compiler.Rendered.BufferFactories
