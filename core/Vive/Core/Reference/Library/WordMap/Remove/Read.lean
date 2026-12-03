-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Transport

/-! Certify the public effect and the mode of the selected pair provider. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

def Route (p : Checked) (proc : CheckedProc) : Operation → Type
  | .remove => Unit
  | .removeEntry => Transport p proc true
  | .takeEntry => Transport p proc false

private def route? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : (q : Operation) → Option (Route p proc q)
  | .remove => some ()
  | .removeEntry => Transport.certify? p proc true
  | .takeEntry => Transport.certify? p proc false

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  shape : Shape proc false 1 (if q.pair then 3 else 2)
  route : Route p proc q
  public_ : Conformance p proc (.public_ q)

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) := do
  if h : Shape proc false 1 (if q.pair then 3 else 2) then
    return ⟨h,← route? p proc q,← conforms? p proc (.public_ q)⟩
  none

theorem Certificate.removes (d : Certificate p proc q) {t : Table} (v : t.Valid) (k : UInt64) :
    Returns p policy (d.public_.cost.bound t.width) (Machine.frame proc (args q t k)) m true (output q t k) m ∧
      Guarantee t k := ⟨d.public_.executes t v k policy m,guarantee v k⟩

end Remove

end Vive.Core.Reference.Library.WordMap
