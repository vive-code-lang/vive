-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Results
import Vive.Core.Native.ScalarC.Hosted.Adapter
import Vive.C.Scalar.Foreign.Program

/-! Validate a worker call to a parsed adapter. Both synchronous
    statuses must select the corresponding caller label, and its
    subsequent reads must be supplied by the declared return modes. -/
namespace Vive.Core.Native.ScalarC.Hosted
open Vive.C.Scalar
open Reference

structure Bridge (registry : Catalog) (p : Checked) (texts : List String) where
  caller : Group.Member p texts
  pc : Nat
  name : String
  types : List Ty
  args : List Nat
  yes : Nat
  no : Nat
  site : Invocation
  callee : Adapter registry p texts name site.symbol

variable {registry : Catalog} {p : Checked} {texts : List String}

namespace Bridge
variable (b : Bridge registry p texts)

abbrev proc := b.callee.proc
abbrev handler := b.callee.handler
abbrev profile := ports b.proc.decl
abbrev address := b.caller.worker.address
abbrev operation : Op := .call b.name b.types b.args []
abbrev instruction : Instr := .step b.operation b.yes b.no
def edge (ok : Bool) := if ok then b.yes else b.no
def mask (n : Typing.Notes) (pc : Nat) := (Group.info n b.caller.proc pc).frame

abbrev mode (n : Typing.Notes) : Group.Modes Port := fun i _ parent child port =>
  parent.ty = .u64 ∧ child.ty = .u64 ∧
  (port.initial → Typing.Holds (b.mask n b.pc) i true) ∧ (port.initial = false → child.pointer)

abbrev Provides (n : Typing.Notes) (ok : Bool) :=
  Group.Bridge.ProvidesAfter b.args b.proc.decl (b.mask n b.pc) (b.mask n (b.edge ok)) ok

instance : Decidable (b.Provides n ok) := by unfold Provides; infer_instance

abbrev Exit (n : Typing.Notes) (ok : Bool) :=
  b.site.exit ok = C.label (b.edge ok) ∧ b.edge ok ∈ b.caller.pcs ∧ b.Provides n ok

abbrev Enter (n : Typing.Notes) :=
  Group.Enter b.caller.worker b.site b.args b.profile.length b.handler.params b.profile (b.mode n)

instance : Decidable (b.Enter n) := by
  letI (i j : Nat) (x y : Variable) (s : Port) : Decidable (b.mode n i j x y s) := by unfold mode; infer_instance
  unfold Enter
  infer_instance

abbrev Refuses (n : Typing.Notes) :=
  Typing.refuses (Typing.env p b.caller.proc.decl n.plan) b.pc (Group.info n b.caller.proc b.pc) b.operation ∨ b.yes = b.no

def Handles (decls : Option (List String)) (n : Typing.Notes) :=
  Declared decls b.handler ∧
    b.Enter n ∧ b.Refuses n ∧ b.Exit n true ∧ b.Exit n false

instance [Decidable (Declared ds b.handler)] : Decidable (b.Handles ds n) := by unfold Handles; infer_instance

abbrev Valid (decls : Option (List String)) (n : Typing.Notes) :=
  (Worker.resolve texts b.site.symbol).isNone ∧ b.Handles decls n

end Bridge

inductive Bound (registry : Catalog) (decls : Option (List String)) :
    Typing.Notes → Group.Member p texts → Nat → Instr → Block → Prop where
  | checked (b : Bridge registry p texts) (valid : b.Valid decls n) :
      Bound registry decls n b.caller b.pc b.instruction (.call b.site)
  | pair (proof : Product.rule n f pc i b) : Bound registry decls n f pc i b
  | table (proof : Results.Point f.proc f.worker f.pcs pc b) : Bound registry decls n f pc i b

private def readBlock (registry : Catalog) (headers : Headers decls) (workers : Worker.Index texts)
    (handlers : DefinitionIndex Vive.C.Scalar.Foreign.Parser.read texts) : Group.Reader (Bound registry (p := p) (texts := texts) decls) :=
  fun n f pc i block => match i,block with
    | .step (.call name types args []) yes no,.call site => do
      unless (p.findProc? name).any (·.decl.nativeLeaf.isSome) do return none
      let callee ← inspect registry p texts name site.symbol
        ⟨handlers.get (·.name) site.symbol, (handlers.first (·.name) site.symbol).symm⟩
      let b : Bridge registry p texts := ⟨f,pc,name,types,args,yes,no,site,callee⟩
      letI := headers.check b.handler
      if h : (workers.get (·.name) site.symbol).isNone ∧ b.Handles decls n then
        pure (some ⟨.checked b ⟨by simpa only [Worker.indexed] using h.1,h.2⟩⟩)
      else throw s!"{name}: unproved external argument transfer or return path"
    | ins,body => do
      if let some valid := Product.check f.proc f.worker f.pcs ins body then return some ⟨.pair valid.down⟩
      return (Results.check f.resultTables.get f.worker f.pcs pc body).map fun valid => ⟨.table valid.down⟩

abbrev Image (registry : Catalog) (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes)
    (decls : Option (List String) := none) :=
  Group.Image p name symbol u notes (Bound registry decls)

def inspectUnit (registry : Catalog) (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes)
    (decls : Option (List String) := none) : Result (Image registry p name symbol u notes decls) :=
  let workers := DefinitionIndex.prepare Parser.parseWorker u.definitions
  let handlers := DefinitionIndex.prepare Vive.C.Scalar.Foreign.Parser.read u.definitions
  Group.inspectUnitWith p name symbol u notes (readBlock registry ⟨_,rfl⟩ workers handlers) workers

end Vive.Core.Native.ScalarC.Hosted
