-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Demands
import ViveProofs.Expressions.Resources.Translation

/-!
# Declared outputs of source functions with resources

`certify` reads the original client and supplier declarations.
The result proof uses their declared types and the source
protocol. A copyable result supplies a packet of words satisfying
`Lexical.Results.Holds` at the original Surface type. A stored
record has the declared fields, and a stored alternative has its
declared carrier ordinal and active payload. The interpretation
of an opaque resource is a parameter indexed by its Surface type.

The selected certificate states whether it needs the input
profiles. Its supplier mode is one of the following.

* `arbitrary` permits every opaque transition.
* `carriers` requires the live word fields and word references
  listed by the supplied prototype at the selected exit.
* `signatures` also requires the stored nominal result and
  returned lexical grants of supplied operations, and the declared
  payloads of opaque value helpers.

The source proof verifies the inputs of interpreted helpers and
uses their checked outputs recursively. The result layout, proofs
and choice of suppliers can be inspected before deployment.
-/
namespace ViveProofs.Ownership
open Vive.Core Reference

namespace Results

open Vive.Compiler.Correspondence
open ViveProofs.Expressions.Resources (Text Meaning Declarations)
open Lexical.Owned.Results (Selection Nominal wrapped)

structure Reader (text : Text) where
  program : Lexical.Owned.Exact.Program
  parsed : text.program = .ok program
  names : List String

def Reader.fromDeclarations {text : Text} (declarations : ViveProofs.Expressions.Resources.Declarations) (hit : text.declarations = .ok declarations) : Reader text :=
  ⟨declarations.program,by simp [Text.program,hit,Except.map],declarations.entries.map Prod.fst⟩

def reader (text : Text) : Result (Reader text) :=
  match parsed : text.declarations with
  | .error why => .error why
  | .ok source => .ok (Reader.fromDeclarations source parsed)

structure ResultProof (text : Text) (name : String) extends Reader text where
  selected : Lexical.Owned.Results.Selection program names name

def Reader.check (r : Reader text) (name : String) : Result (ResultProof text name) := do
  return ⟨r,← Lexical.Owned.Results.select r.program r.names name⟩

def certify (text : Text) (name : String) : Result (ResultProof text name) := do
  (← reader text).check name

namespace ResultProof

variable (proof : ResultProof text name) {policy : RunPolicy} {oracle : Provider.Oracle σ}

def supplier (owner : Nominal) (policy : RunPolicy) (oracle : Provider.Oracle σ) :=
  ∀ meaning, text.read name = .ok meaning → proof.selected.requirements (meaning.supply policy oracle) owner

theorem original {meaning : ViveProofs.Expressions.Resources.Meaning} (read_ : text.read name = .ok meaning) : meaning.program = proof.program :=
  Except.ok.inj ((Text.authored read_).symm.trans proof.parsed)

private theorem lexical (given : proof.supplier owner policy oracle) (result : text.produces policy oracle name args m h bit out n k) :
    ∃ supply, proof.selected.requirements supply owner ∧ Lexical.Owned.Exact.Produces proof.program supply name args m h bit out n k := by
  obtain ⟨meaning,read_,run⟩ := result
  unfold ViveProofs.Expressions.Resources.Meaning.produces at run
  rw [proof.original read_] at run
  exact ⟨_,given meaning read_,run⟩

theorem payload (input : proof.selected.proof.inputs owner args) (given : proof.supplier owner policy oracle)
    (result : text.produces policy oracle name args m h true out n k) :
    proof.selected.proof.accepts owner out := by
  obtain ⟨supply,reply,seen⟩ := proof.lexical given result
  exact proof.selected.payload input reply seen

theorem packet (copy : proof.selected.copyable) (input : proof.selected.proof.inputs owner args)
    (given : proof.supplier owner policy oracle) (result : text.produces policy oracle name args m h true out n k) :
    ∃ ws, out.toList.drop (proof.program.contracts name).first = ws.map wrapped ∧
      Lexical.Results.Holds (Lexical.Shape.read proof.selected.proof.src.types proof.selected.proof.src.fn.result) ws := by
  obtain ⟨supply,reply,seen⟩ := proof.lexical given result
  exact proof.selected.packet copy input reply seen

theorem deployed (worker : ViveProofs.Expressions.Resources.Certificate text compiled name target)
    (valid : worker.accepts args oracle) (input : proof.selected.proof.inputs owner args)
    (given : proof.supplier owner policy oracle)
    (result : ViveProofs.Expressions.Resources.CompiledEmits text.program compiled name target policy oracle args m h true out n k) :
    proof.selected.proof.accepts owner out :=
  proof.payload input given ((worker.emits_iff valid).mpr result)

end ResultProof

end Results

end ViveProofs.Ownership
