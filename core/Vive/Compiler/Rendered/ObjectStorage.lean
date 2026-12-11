-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Pair
import Vive.C.Objects.Managed.Export
import Vive.Compiler.Rendered.Objects
import Vive.Compiler.Rendered.Emitted

namespace Vive.Compiler.Rendered.ObjectStorage
open Core
open Native.ObjectC.Managed (Agreement)
open C.Service (Profile)
open C.Service.Body.Parser (Selection)
abbrev ordinary : Profile := {observe := false}
def initial (p : Checked) : Reference.Memory := {regions := p.byteData.map ByteArray.mk}

def accepts (q : CheckedProc) (arity : Nat) :=
  q.decl.nativeLeaf.isNone ∧ q.decl.args.map (·.live) = List.replicate arity true ++ [false] ∧
    (q.decl.args.take arity).all (fun s => s.ty == .word)
instance : Decidable (accepts q arity) := by unfold accepts; infer_instance

abbrev Profiled (p : Checked) (q : CheckedProc) (u : C.TranslationUnit) (name : String)
    (xs : List UInt64) (fuel : Nat) (cfg : Profile) :=
  Agreement p q (C.Objects.Managed.parse u cfg) name xs (initial p) fuel

structure Certificate (p : Checked) (root : String) (u : C.TranslationUnit) (symbol : String) (xs : List UInt64) where
  proc : CheckedProc
  named : p.findProc? root = some proc
  signature : accepts proc xs.length
  fuel : Nat
  primary : Profiled p proc u symbol xs fuel ordinary
  covered : ∀ cfg, cfg.observe = false → Nonempty (Profiled p proc u symbol xs fuel cfg)

abbrev Ordinary (u : C.TranslationUnit) (a : C.Service.Body.Definitions → Type) :=
  a (C.Objects.Managed.parse u ordinary)

structure Profiles (u : C.TranslationUnit) (a : C.Service.Body.Definitions → Type) where
  primary : Ordinary u a
  covered : ∀ cfg, cfg.observe = false → Nonempty (a (C.Objects.Managed.parse u cfg))

/-- Pass the prepared reader into the traversal so every profile
    shares one normalization of the selected unit. -/
private def validateProfiles (input : Selection.Reader (C.Objects.Managed.unguarded u))
    {a : C.Service.Body.Definitions → Type} (test : ∀ ds, Result (a ds)) : Result (Profiles u a) := do
  let parse := fun key => C.Service.Body.Parser.compileWith u key (typed := true)
  have same (cfg : Profile) : parse (input.read cfg) = C.Objects.Managed.parse u cfg := by
    rw [input.same cfg]
    rfl
  let first := input.read ordinary
  let base ← test (parse first)
  let visit (cfg : Profile) : Result (PLift (cfg.observe = false → Nonempty (a (C.Objects.Managed.parse u cfg)))) := do
    if disabled : cfg.observe = true then return ⟨by simp [disabled]⟩
    let key := input.read cfg
    let verified : a (parse key) ←
      if equal : key = first then pure (equal.symm ▸ base) else test (parse key)
    return ⟨fun _ => ⟨same cfg ▸ verified⟩⟩
  let proof ← Certification.all visit Profile.all
  let primary : a (C.Objects.Managed.parse u ordinary) := same ordinary ▸ base
  return ⟨primary,fun cfg => proof.down cfg cfg.listed⟩

def profiles (u : C.TranslationUnit) {a : C.Service.Body.Definitions → Type}
    (test : ∀ ds, Result (a ds)) : Result (Profiles u a) :=
  validateProfiles (Selection.prepare (C.Objects.Managed.unguarded u)) test

def inspect (p : Checked) (root : String) (u : C.TranslationUnit) (sym : String) (xs : List UInt64) (fuel := 100000) :
    Result (Certificate p root u sym xs) :=
  match named : p.findProc? root with
  | none => .error "unknown managed worker"
  | some proc => do
    if sig : accepts proc xs.length then
      let all ← profiles u fun ds => Native.ObjectC.Managed.check p proc ds sym xs (initial p) fuel
      return ⟨proc,named,sig,fuel,all.primary,all.covered⟩
    throw "managed worker expects a different initial argument tuple"

structure Emission (p : Checked) (l : Native.Lowering) (root : String) (xs : List UInt64) where
  compiled : Emitted l
  cert : Certificate p root compiled.unit (l.toModule.symbol root) xs

def verifyWorker (p : Checked) (l : Native.Lowering) (root : String) (xs : List UInt64) (fuel := 100000) :
    Result (Emission p l root xs) := do
  let compiled ← Emitted.read l
  return ⟨compiled,← inspect p root compiled.unit (l.toModule.symbol root) xs fuel⟩

def scalar (t : C.Objects.Managed.Tree C.Objects.Managed.Output) :=
  ∀ row ∈ Native.ObjectC.Managed.paths t, (C.Objects.Managed.scalar row.2.value).isSome
instance : Decidable (scalar t) := by unfold scalar; infer_instance

structure Entry (p : Checked) (root : String) (u : C.TranslationUnit) (symbol : String) (xs : List UInt64) where
  adapter : C.Scalar.Adapter
  parsed : C.Resources.Factory.wrapper u symbol = some adapter
  signature : C.Objects.Managed.single adapter xs.length
  worker : Certificate p root u adapter.target xs
  result : scalar worker.primary.results

def entry? (p : Checked) (root : String) (u : C.TranslationUnit) (symbol : String) (xs : List UInt64) (fuel := 100000) :
    Result (Entry p root u symbol xs) :=
  match hit : C.Resources.Factory.wrapper u symbol with
  | none => .error "unknown managed worker adapter"
  | some a => do
    if sig : C.Objects.Managed.single a xs.length then
      let worker ← inspect p root u a.target xs fuel
      if scalar_ : scalar worker.primary.results then return ⟨a,hit,sig,worker,scalar_⟩
      throw "result is not a staged scalar"
    throw "unsupported managed adapter arguments"

structure Artifact (source : Checked) (root symbol : String) (xs : List UInt64) (action : Result C.Export) where
  product : C.Export
  emitted : action = .ok product
  adapter : Entry source root product.unit symbol xs

def readArtifact (source : Checked) (root symbol : String) (xs : List UInt64) (action : Result C.Export) (fuel := 100000) :
    Result (Artifact source root symbol xs action) :=
  match action with
  | .error e => .error e
  | .ok u => do return ⟨u,rfl,← entry? source root u.unit symbol xs fuel⟩

structure Issued (req : Request) (p : Checked) (name : String) (xs : List UInt64) where
  source : Checked
  selected : Objects.specialize req p name = .ok source
  artifact : Artifact source name req.symbol xs (req.emit p name)

def verify (req : Request) (p : Checked) (name : String) (xs : List UInt64) (fuel := 100000) : Result (Issued req p name xs) :=
  match sel : Objects.specialize req p name with
  | .error e => .error e
  | .ok source => do return ⟨source,sel,← readArtifact source name req.symbol xs (req.emit p name) fuel⟩

end Vive.Compiler.Rendered.ObjectStorage
