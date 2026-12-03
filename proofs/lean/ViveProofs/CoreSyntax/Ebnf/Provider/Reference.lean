-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reference
import ViveProofs.CoreSyntax.Ebnf.Provider.Typed

/-! Certify a physical provider’s source header, including its
    callable and native names, annotations and signature clauses. -/
namespace ViveProofs.CoreSyntax.Ebnf.Reference
open Vive.Core (Result)
open Vive.Source (ForeignBinding)

def providerRules (r : Reference md) : Provider.Rules r.rules := ⟨r.providers,r.methods,r.storage⟩

def readProvider (r : Reference md) (line : Vive.Source.Line) :
    Result {b : ForeignBinding // Provider.Declaration r.rules line.words b} :=
  if head : Provider.starts line.words then
    match parsed : (File.header line).foreignBinding with
    | .error reason => .error reason
    | .ok b =>
      if roles : Provider.valid b then
        .ok ⟨b,(r.providerRules.declaration_iff (d := File.header line) rfl).mp ⟨head,parsed,roles⟩⟩
      else .error "expected a declaration name, native target and well-formed provider annotations"
  else .error "expected a trusted foreign declaration"

end ViveProofs.CoreSyntax.Ebnf.Reference
