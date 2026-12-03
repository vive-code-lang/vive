-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Ambient.Catalog
import Vive.Core.Native.ScalarC.Hosted.Adapter
import Vive.C.Floating.Hosted.Services
import Vive.C.TranslationUnit

/-!
# A synchronous leaf linked by its private symbol

A word provider is checked against the selected source declaration,
the parsed C adapter’s operand and exit maps, and the symbol that it
invokes. The numerical path identifies the exact ambient
operation or expression. Both observations describe the actual target
selected by the mixed C resolver.
-/

namespace Vive.Core.Native.FloatingC.Hosted

open C.Floating.Hosted (Handler)
open ScalarC.Hosted (Adapter catalog)
variable {p : Checked} {u : C.TranslationUnit}

abbrev WordAdapter (p : Checked) (u : C.TranslationUnit) (n sym : String) := Adapter (catalog p) p u.definitions n sym
abbrev Carrier (a : WordAdapter p u n sym) := ∀ v ∈ a.handler.params, v.ty = .u64

inductive Leaf (p : Checked) (u : C.TranslationUnit) (n sym : String) where
  | numeric (a : Ambient.Leaf p u.definitions n sym)
  | words (a : WordAdapter p u n sym) (carrier : Carrier a)
      (first : C.Floating.Ambient.resolve u.definitions sym = none)

namespace Leaf
variable (c : Leaf p u n sym)

def proc : CheckedProc := match c with
  | .numeric a => a.proc
  | .words a .. => a.proc

def native : NativeLeaf := match c with
  | .numeric a => .ambient a.op
  | .words a .. => .external a.handler.symbol

def handler : Handler := match c with
  | .numeric a => .numeric a.handler
  | .words a .. => .words a.handler

theorem selected : p.findProc? n = some c.proc := by
  cases c with
  | numeric a => exact a.selected
  | words a => exact a.selected

theorem declared : c.proc.decl.nativeLeaf = some c.native := by
  cases c with
  | numeric a => exact a.declared
  | words a => exact a.external

theorem resolved : C.Floating.Hosted.resolve u.definitions sym = some c.handler := by
  cases c with
  | numeric a => simp [C.Floating.Hosted.resolve,handler,a.resolved]
  | words a _ first => simp [C.Floating.Hosted.resolve,handler,a.resolved,first]

end Leaf

def lookup (p : Checked) (u : C.TranslationUnit) : (name sym : String) → Result (Leaf p u name sym) :=
  let numeric := Ambient.Tables.prepare u.definitions
  let words := C.Scalar.DefinitionIndex.prepare C.Scalar.Foreign.Parser.read u.definitions
  let reg := catalog p
  fun name sym => match (p.findProc? name).bind (·.decl.nativeLeaf) with
    | some (.external _) => do
      let a ← ScalarC.Hosted.inspect reg p u.definitions name sym
        ⟨words.get (·.name) sym,(words.first (·.name) sym).symm⟩
      if valid : Carrier a then
        match h : numeric.resolve sym with
        | none => return .words a valid ((numeric.spec sym).trans h)
        | some _ => throw s!"{name}: overlapping numeric and word adapters"
      else throw s!"{name}: incompatible C provider types"
    | _ => (numeric.lookup p name sym).map Leaf.numeric

end Vive.Core.Native.FloatingC.Hosted
