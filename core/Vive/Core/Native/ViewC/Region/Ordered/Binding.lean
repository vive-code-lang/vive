-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Matrix.Binding
import Vive.C.Views.Region.Ordered.Parser
import Vive.Core.Reference.Ambient.Region.Ordered.Reader

/-!
Bind the postlude registers read from the ordered helper to its exact source instructions.
-/

namespace Vive.Core.Native.ViewC.Region.Ordered

open C.Views.Region.Matrix (Kernel)
open C.Views.Region.Ordered (Final)
open Reference.Ambient.Region.Ordered (Code Tail)

def tail (k : Kernel) (f : Final) : Tail := ⟨f.cursor,f.offset,f.first,f.raw,k.sample,f.output⟩
def validate (k : Kernel) (f : Final) (p : Checked) (q : CheckedProc) :=
  Reference.Ambient.Region.Ordered.certify (tail k f) (Matrix.recipe k) p q

def Body (k : Kernel) (p : Checked) (q : CheckedProc) : Option Final → Type
  | none => Reference.Ambient.Region.Matrix.Code (Matrix.recipe k) p q
  | some f => Reference.Ambient.Region.Ordered.Code (tail k f) (Matrix.recipe k) p q

def rows (k : Kernel) (p : Checked) (q : CheckedProc) : (f : Option Final) → Option (Body k p q f)
  | none => Matrix.validate k p q
  | some f => validate k f p q

def common {f : Option Final} (b : Body k p q f) : Reference.Ambient.Region.Matrix.Prefix (Matrix.recipe k) p q :=
  match f with
  | none => b.toPrefix
  | some _ => b.rows

end Vive.Core.Native.ViewC.Region.Ordered
