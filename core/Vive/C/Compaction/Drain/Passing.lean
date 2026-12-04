-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Reader
import Vive.C.Compaction.Worker.Actions

/-! The two pointer parameters of a helper carry the projected
cursor and the caller's result. The first can also be a shared loan. -/
namespace Vive.C.Compaction.Drain
open Scalar (Place)
open Into (dst)

def pass (x y f : Place) (edit : Bool := true) : List Route := [⟨x,f,edit⟩,⟨y,dst,true⟩]
def intoArgs (x y : Place) := pass x y Into.resident
def drainArgs (x y : Place) := pass x y resident

theorem sent (s : State α) : send s (pass x y f edit) f = s x := by simp [send,pass]

theorem sentOut (s : State α) (distinct : dst ≠ f) : send s (pass x y f edit) dst = s y := by
  simp [send,pass,distinct]

theorem resumed (s t : State α) : receive s t (pass x y f) x = t f := by simp [receive,pass]

theorem resumedOut (s t : State α) (ne : y ≠ x) : receive s t (pass x y f edit) y = t dst := by
  simp [receive,pass,ne]

theorem rest (s t : State α) (a : p ≠ x) (b : p ≠ y) : receive s t (pass x y f edit) p = s p := by
  simp [receive,pass,a,b]

theorem isDst : dst ≠ resident := by decide
theorem isInner : dst ≠ Into.resident := by decide
theorem isItem : dst ≠ inner := by decide

variable {s : State α}

theorem Takes.args (h : Takes lookup w t back) :
    routes s nextArgs h.next.worker.params = some (intoArgs inner dst) := by rw [h.child.parameters]; rfl

def lent := pass resident dst Into.resident false

theorem Views.args (h : Views lookup w t) (alias_ : s s2 = some (.reference (project Rearrange.a0 1))) :
    routes s viewArgs h.see.worker.params = some lent := by
  rw [h.child.parameters]
  have read : (Argument.value s2 1).link (shared t.innerRef) s = some ⟨resident,Into.resident,false⟩ := by
    simp [Argument.value,Argument.link,shared,alias_,resident,Into.resident,Into.src,Rearrange.a0,project]
  change routes s viewArgs [shared t.innerRef,pointer "vv_slice" "a1"] = some lent
  unfold viewArgs
  rw [routes,read]
  rfl

theorem Finishes.counted (h : Finishes lookup w t) :
    routes s countArgs h.size.worker.params = some (intoArgs carried s2) := by rw [h.measure.parameters]; rfl

theorem Finishes.recovered (h : Finishes lookup w t) :
    routes s recoverArgs h.recover.worker.params = some (intoArgs carried dst) := by rw [h.recovery.parameters]; rfl

theorem Closes.taken (h : Closes lookup w t d) :
    routes s popArgs h.next.worker.params = some (drainArgs resident s2) := by rw [h.takes.form.params]; rfl

theorem Closes.ended (h : Closes lookup w t d) :
    routes s finishArgs h.finish.worker.params = some (drainArgs resident dst) := by rw [h.finishes.form.params]; rfl

end Vive.C.Compaction.Drain
