-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.DefinitionIndex
import Vive.C.Floating.Ambient.Formula.Call
import Vive.C.Floating.Ambient.Half

/-!
# Finding a numeric or formula handler by its C worker symbol

The lookup is entirely on the C side. It selects a single-instruction
adapter when present, then a formula adapter. A complete certificate
links this lookup to the declaration of the source worker. A single
instruction issues a numerical event under the strict call policy.
A formula carries its own parsed policy and result row.
-/

namespace Vive.C.Floating.Ambient

open IEEE.Ambient
open IEEE.Ambient.Formula (Host)

def resolveWith (read : String → Option α) (name : α → String) (texts : List String) (symbol : String) :=
  texts.findSome? fun text => (read text).filter (name · == symbol)

theorem definition_of_resolve {read : String → Option α} (hit : resolveWith read name texts symbol = some adapter) :
    ∃ text ∈ texts, read text = some adapter ∧ name adapter = symbol := by
  let index := C.Scalar.DefinitionIndex.prepare read texts
  have found : index.get name symbol = some adapter := (index.first name symbol).trans hit
  obtain ⟨row, found, eq⟩ := Option.map_eq_some'.mp found
  have present := index.selected found
  rw [eq] at present
  exact ⟨row.1,present⟩

abbrev resolveSingle := resolveWith readAdapter Adapter.name
abbrev resolveCast (ts : List String) := resolveWith (Half.read ts) Half.Adapter.name ts
abbrev resolveFormula := resolveWith Formula.readFunction Formula.Function.name

inductive Handler where
  | single (a : Adapter)
  | cast (a : Half.Adapter)
  | formulas (f : Formula.Function)

def Handler.params : Handler → List Scalar.Variable
  | .single a => a.params
  | .cast a => a.params
  | .formulas f => f.params

def Handler.inputs : Handler → List Port
  | .single a => a.operation.inputs
  | .cast a => a.method.inputs
  | .formulas f => f.program.inputs

def Handler.outputs : Handler → List Port
  | .single a => [a.operation.output]
  | .cast a => a.method.outputs
  | .formulas f => f.program.outputs

def resolve (texts : List String) (symbol : String) :=
  (resolveSingle texts symbol).map Handler.single <|> (resolveFormula texts symbol).map Handler.formulas <|>
    (resolveCast texts symbol).map Handler.cast

def Handler.Run (h : Handler) (host : Host σ) (args : Scalar.Store) (before : σ)
    (ok : Bool) (result : Scalar.Store) (after : σ) :=
  match h with
  | .single a => a.Run (host.numeric .strictCall) args before ok result after
  | .cast a => a.Run host.binary16 args before ok result after
  | .formulas f => f.Run host args before ok result after

end Vive.C.Floating.Ambient
