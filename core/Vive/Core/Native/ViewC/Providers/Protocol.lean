-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Foreign.Protocol
import Vive.Core.Native.ViewC.Ambient.Routing
import Vive.Core.Native.ViewC.Providers.Routing

/-! Choose the source grant and verified call-site evidence for
    the declared provider interface. All use the same view-group
    rules for each ordinary worker instruction. -/
namespace Vive.Core.Native.ViewC.Providers
open C.Views.Foreign (Protocol)

def Covered (v : Protocol) (p : Checked) : Prop :=
  match v with
  | .words => ScalarC.Hosted.Covers (ScalarC.Hosted.catalog p) p
  | .borrowed => Foreign.Covers (Foreign.catalog p) p
  | .ambient => Ambient.Covered p

instance : Decidable (Covered v p) := by cases v <;> unfold Covered <;> infer_instance

/-- The supplied services realize the source grant. A numerical call
    executes the inspected handler under its declared host arithmetic. -/
inductive Connection (src : Checked) {σ : Type} : (v : Protocol) → Reference.Provider.Oracle σ → v.Host σ → Prop where
  | words {host} (sup : ScalarC.Hosted.Supplies (ScalarC.Hosted.catalog src) host) :
      Connection src .words (ScalarC.Hosted.oracle (ScalarC.Hosted.catalog src) host) host
  | borrowed {host} (sup : Foreign.Supplies (Foreign.catalog src) host) :
      Connection src .borrowed (Foreign.oracle (Foreign.catalog src) host) host
  | ambient (env : C.Views.Ambient.Services σ) (sup : Foreign.Supplies (Foreign.catalog src) env.external) :
      Connection src .ambient (Ambient.serve (Foreign.catalog src) env) env.host

def handler (v : Protocol) (source : Checked) (decls : List String) : Group.ExternalRule p texts :=
  match v with
  | .words => rule (ScalarC.Hosted.catalog source) decls
  | .borrowed => Foreign.rule (Foreign.catalog source) decls
  | .ambient => Ambient.rule (Foreign.catalog source) decls

abbrev Workers (v : Protocol) (source p : Checked) (name sym : String) (u : C.TranslationUnit) :=
  Group.Image p name sym u .entire (handler v source u.declarations)

def read (v : Protocol) (source p : Checked) (name sym : String) (u : C.TranslationUnit)
    (workers : C.Views.Program.Index u.definitions) : Result (Workers v source p name sym u) := do
  let leaves := fun key => (p.findProc? key).any (·.decl.nativeLeaf.isSome)
  let all ← Group.members p u.definitions (name,sym) leaves workers
  let reader : Group.ProviderReader (p := p) (texts := u.definitions) (handler v source u.declarations) :=
    match v with
    | .words => calls (ScalarC.Hosted.catalog source) u.declarations (.prepare workers)
    | .borrowed => Foreign.calls (Foreign.catalog source) u.declarations (.prepare workers)
    | .ambient => Ambient.calls (Foreign.catalog source) u.declarations (.prepare workers)
  Group.group .entire sym u all reader

end Vive.Core.Native.ViewC.Providers
