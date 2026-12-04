-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.Bytes.Order.Guard.Reader
import Vive.Compiler.Correspondence.Equality

/-! The two-operand byte equality guard reports the comparison
    through the exit channel of its public signature. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog
open Reference.Library.Bytes.Order
def byteGuard := rule "Bytes.Order.Guard.spec" "two byte views"
  "succeeds when their lengths and all corresponding octets are equal"
  "refuses a length or byte difference" "retains both descriptors and memory"
  "constant Reference instructions" Guard.spec Guard.read?
def bySignature (name : String) (p : Proc) (args : List Ty) : Option Rule :=
  if name="byte_equal" ∧ args=[] ∧ p.args.map (·.ty)=[Ty.bytes,Ty.bytes] then some byteGuard else none
end Catalog

end ViveProofs.Libraries.Authored
