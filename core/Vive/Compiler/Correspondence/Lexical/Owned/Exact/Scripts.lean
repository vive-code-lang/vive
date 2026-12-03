-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Joins
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Grants
import Vive.Compiler.Correspondence.Marked.Series.Source

/-!
# Reading the authored source protocol

Ordinary bodies keep their own phases and current grants. A run
of successive matches can split at the lexical joins. The source
reader determines those pieces and their original dispatch name.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

inductive Scripts where
  | body (plan : Protocol)
  | series (target : String) (pieces : List Protocol)

def Scripts.protocol (scripts : Scripts) (sig : Signature) : Protocol :=
  match scripts with
  | .body plan => plan
  | .series _ parts => Joins.sequence sig.first parts

private def sequence? (decl : Expression.Source) (records : List Record) : Option Scripts := do
  let op ← Series.candidate decl
  let (target,_,_) ← (Marked.provider decl op).toOption
  let parts ← (Series.read decl records).toOption
  return .series target (parts.map fun p => p.script.protocol p.ports 0)

def Scripts.read (decl : Expression.Source) (records : List Record) : Option Scripts := do
  if let some parts := sequence? decl records then return parts
  let frame ← (Body.interface decl).toOption
  let roles := loans decl frame
  let interpret := if roles.isEmpty then Body.Script.protocol else withGrants roles
  let body ← (Body.read decl records .phases interpret).toOption
  return .body (interpret body.ports 0 body.script)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
