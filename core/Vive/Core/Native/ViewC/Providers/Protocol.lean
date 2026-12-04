-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Foreign.Protocol
import Vive.Core.Native.ViewC.Foreign.Routing
import Vive.Core.Native.ViewC.Providers.Routing

/-! Choose the source grant and verified call-site evidence for
    the declared provider interface. Both use the same view-group
    rules for each ordinary worker instruction. -/
namespace Vive.Core.Native.ViewC.Providers
open C.Views.Foreign (Protocol)

def Covered (v : Protocol) (p : Checked) : Prop :=
  match v with
  | .words => ScalarC.Hosted.Covers (ScalarC.Hosted.catalog p) p
  | .borrowed => Foreign.Covers (Foreign.catalog p) p

instance : Decidable (Covered v p) := by cases v <;> unfold Covered <;> infer_instance

def contract (v : Protocol) (source : Checked) : v.Host σ → Prop :=
  match v with
  | .words => ScalarC.Hosted.Supplies (ScalarC.Hosted.catalog source)
  | .borrowed => Foreign.Supplies (Foreign.catalog source)

def semantics (v : Protocol) (source : Checked) : v.Host σ → Reference.Provider.Oracle σ :=
  match v with
  | .words => ScalarC.Hosted.oracle (ScalarC.Hosted.catalog source)
  | .borrowed => Foreign.oracle (Foreign.catalog source)

def handler (v : Protocol) (source : Checked) (decls : List String) : Group.ExternalRule p texts :=
  match v with
  | .words => rule (ScalarC.Hosted.catalog source) decls
  | .borrowed => Foreign.rule (Foreign.catalog source) decls

abbrev Workers (v : Protocol) (source p : Checked) (name sym : String) (u : C.TranslationUnit) :=
  Group.Image p name sym u .entire (handler v source u.declarations)

def read (v : Protocol) (source p : Checked) (name sym : String) (u : C.TranslationUnit) :
    Result (Workers v source p name sym u) :=
  match v with
  | .words => inspect (ScalarC.Hosted.catalog source) p name sym u
  | .borrowed => Foreign.inspect (Foreign.catalog source) p name sym u

end Vive.Core.Native.ViewC.Providers
