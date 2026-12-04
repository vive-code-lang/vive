-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Interactions
import ViveProofs.Expressions.Resources.Requests
import ViveProofs.Expressions.Resources.Releases
import ViveProofs.Expressions.Clients

/-! Use captured source documents and import bindings to interpret an
    authored value function. Its source invocation and its deployed
    Reference worker have identical ordinary outputs, public grants,
    final memory and host state, and equivalent divergence. A protocol
    certificate also matches faults and blocked calls under the input
    roles and native contracts of the captured documents.
    `Protocol.ordered_iff` includes the releases from every
    suspended caller when a fault interrupts an invocation.
    `Requests.issued_iff` identifies the native leaf, prepared
    slots and world at any pending request before its reply.
    `Interactions.history_iff` preserves each complete native
    history on a divergent invocation, including operations
    reached inside its supplied framed helpers. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

abbrev Files (s : Vive.Source.Files) (name : String) (target := name) :=
  Certificate (.file (.capture s)) (Vive.Compiler.fromFiles s) name target

def certifyFiles (s : Vive.Source.Files) (name : String) (target := name) : Result (Files s name target) :=
  check ((Text.file (.capture s)).read name) (Vive.Compiler.fromFiles s) name target

theorem files_iff (cert : Files s name target) (valid : cert.accepts args oracle) :
    (Text.file (.capture s)).produces policy oracle name args m host ok values final last ↔
    CompiledEmits (Text.file (.capture s)).program (Vive.Compiler.fromFiles s) name target
      policy oracle args m host ok values final last :=
  Certificate.emits_iff cert valid

theorem files_diverge_iff (cert : Files s name target) (valid : cert.accepts args oracle) :
    (Text.file (.capture s)).diverges policy oracle name args m host ↔
      CompiledDiverges (Vive.Compiler.fromFiles s) target policy oracle args m host :=
  Certificate.diverges_iff cert valid

abbrev Client (s : Supplied.Snapshot) (name : String) (target := name) :=
  Certificate (.client (.capture s)) (Clients.compiled s) name target

def certify (s : Supplied.Snapshot) (name : String) (target := name) : Result (Client s name target) :=
  check ((Text.client (.capture s)).read name) (Clients.compiled s) name target

theorem source_iff (cert : Client s name target) (valid : cert.accepts args oracle) :
    (Text.client (.capture s)).produces policy oracle name args m host ok values final last ↔
    CompiledEmits (Text.client (.capture s)).program (Clients.compiled s) name target
      policy oracle args m host ok values final last :=
  Certificate.emits_iff cert valid

theorem client_diverge_iff (cert : Client s name target) (valid : cert.accepts args oracle) :
    (Text.client (.capture s)).diverges policy oracle name args m host ↔
      CompiledDiverges (Clients.compiled s) target policy oracle args m host :=
  Certificate.diverges_iff cert valid

end ViveProofs.Expressions.Resources

