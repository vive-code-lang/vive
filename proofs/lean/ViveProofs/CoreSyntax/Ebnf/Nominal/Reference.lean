-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reference
import ViveProofs.CoreSyntax.Ebnf.Nominal.Checked

/-! Apply the nominal grammar proof to the actual modules and
    the declaration inventory returned by the Core checker. -/
namespace ViveProofs.CoreSyntax.Ebnf.Reference
open Vive.Core (Result Record)
open Vive.Source (Module)

def nominalRules (r : Reference md) : Nominal.Rules r.rules := ⟨r.records,r.fields,r.types,r.numbers⟩

def readNominals (r : Reference md) (ms : List Module) :
    Result {rs : List Record // Nominal.Conforms r.rules ms rs} :=
  match ok : Vive.Compiler.check ms with
  | .error msg => .error msg
  | .ok out => .ok ⟨out.records,r.nominalRules.compiler ok⟩

end ViveProofs.CoreSyntax.Ebnf.Reference
