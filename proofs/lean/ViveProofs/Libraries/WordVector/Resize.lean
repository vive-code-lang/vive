-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Declaration
import Vive.Core.Reference.Library.WordVector.Resize.Reader

/-! VC-007. Resize shortens the vector in place or obtains backing for
    all additional words before writing copies of its scalar argument. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core Reference Library.WordVector

def resizeContract : Contract where
  parameters := [(.edit,collection.resource),(.value,named "Count"),(.value,named "Value")]
  result := .result (named "Done") (named "Refused")

abbrev ResizeCertificate (s : Supplied.Snapshot) (root : String) :=
  collection.Implementation s root resizeContract Resize.Certificate

def inspectResize (t : Supplied.Translation s root) : Result (ResizeCertificate s root) :=
  collection.inspect t "resize" resizeContract Resize.certify?

def certifyResize (s : Supplied.Snapshot) (root := "resize") :
    Result (ResizeCertificate s root) := do inspectResize (← Supplied.certify s root)


theorem ResizeCertificate.resize (c : ResizeCertificate s root) (r : Request) :
    let o := Resize.result r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (Resize.work r)) (r.args .two) r.mem true
      (r.output .two (some o.vec) o.ok 0) o.mem := c.entry.resultAt (c.worker.worker.executes r)

theorem ResizeCertificate.contents (c : ResizeCertificate s root) (r : Request) (ok : (Resize.result r).ok) :
    let o := Resize.result r
    let len := r.a.toNat
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (Resize.work r)) (r.args .two) r.mem true
      (r.output .two (some o.vec) true 0) o.mem ∧ o.vec.Valid ∧ o.vec.len = len ∧
      o.vec.items.toList = r.vec.items.toList.take len ++ List.replicate (len-r.vec.len) r.b :=
  ⟨by simpa [ok] using c.resize r,Resize.resized r ok⟩

theorem ResizeCertificate.refusal (c : ResizeCertificate s root) (r : Request) (h : (Resize.result r).ok = false) :
    let m := (Resize.result r).mem
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (Resize.work r)) (r.args .two) r.mem true
      (r.output .two (some r.vec) false 0) m ∧ m.held = r.mem.held ∧ r.vec.len < r.a.toNat := by
  obtain ⟨same,preserved⟩ := Resize.refused r h
  exact ⟨by simpa [same,h] using c.resize r,preserved⟩

end ViveProofs.Libraries.WordVector
