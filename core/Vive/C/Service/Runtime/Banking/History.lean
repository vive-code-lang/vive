-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Step

/-!
# Observations of contending private-bank requests

An invocation takes effect at its fetch-and-add or its read of an
already installed field. The saved result agrees with the installed
base at unlock. An installed base survives every later operation
on any descriptor in the same run.
-/
namespace Vive.C.Service.Runtime.Banking

inductive Trace (code : Claim) : Machine → List Event → Machine → Prop
  | nil : Trace code t [] t
  | cons (step : Step code lane t emitted u) (tail : Trace code u es z) :
      Trace code t (emitted.toList ++ es) z

inductive History (code : Claim) : Store → List Event → Store → Prop
  | nil : History code s [] s
  | cons (issue : Issued code s e u) (tail : History code u es z) : History code s (e::es) z

theorem Trace.refined (cert : Certificate text mode) (trace : Trace cert.kernel.claim s es t) (valid : s.valid) :
    t.valid ∧ History cert.kernel.claim s.view es t.view := by
  induction trace with
  | nil => exact ⟨valid,.nil⟩
  | @cons lane before emitted u rest end_ step tail ih =>
    obtain ⟨next,spec⟩ := step.refines cert valid
    obtain ⟨done,later⟩ := ih next
    refine ⟨done,?_⟩
    cases emitted
    · change before.view = u.view at spec
      rw [spec]
      exact later
    · exact .cons spec later

theorem Trace.serial (cert : Certificate text mode) (trace : Trace cert.kernel.claim (.free s) es (.free t)) :
    History .standard s es t := by
  have := (trace.refined cert trivial).2
  rw [cert.shape] at this
  exact this

def Installed (w : Store) (k : Nat) (v : UInt64) := w.pairs k = ⟨0,v⟩

def Shares (e : Event) (k : Nat) (v : UInt64) : Prop :=
  match e with
  | .reserve .. => True
  | .claim _ slot _ first | .reply _ slot first => slot = k → first = v

theorem Issued.installed (issued : Issued .standard s e z) (fixed : Installed s k v) :
    Installed z k v ∧ Shares e k v := by
  cases e with
  | reserve _ n _ => rw [issued.2]; exact ⟨fixed,trivial⟩
  | reply _ slot first =>
    rw [←issued.2]
    refine ⟨fixed,fun same => ?_⟩
    subst slot
    exact congrArg Banks.Pair.first (issued.1.symm.trans fixed)
  | claim _ slot count first =>
    obtain ⟨_,eq⟩ := issued
    by_cases right : slot = k
    · subst slot
      have empty : (s.pairs k).pending = 0 := congrArg Banks.Pair.pending fixed
      rw [passive empty] at eq
      cases eq
      exact ⟨fixed,fun _ => congrArg Banks.Pair.first fixed⟩
    · cases eq
      exact ⟨by simpa [Installed,Claim.runAt,Store.put,right] using fixed,fun same => (right same).elim⟩

theorem History.stable (h : History .standard s es t) (fixed : Installed s k v) :
    Installed t k v ∧ ∀ e ∈ es, Shares e k v := by
  induction h with
  | nil => exact ⟨fixed,by simp⟩
  | cons first rest ih =>
    obtain ⟨next,ok⟩ := first.installed fixed
    obtain ⟨done,remain⟩ := ih next
    exact ⟨done,fun e mem => (List.mem_cons.mp mem).elim (fun same => same.symm ▸ ok) (remain e)⟩

theorem Issued.claimed (hit : Issued .standard s (.claim lane k n first) t) : Installed t k first := by
  obtain ⟨_,eq⟩ := hit
  by_cases h : (s.pairs k).pending = 0
  · rw [passive h] at eq
    cases eq
    exact cleared h
  · rw [active h] at eq
    cases eq
    exact Store.read _ _ _

theorem History.pair (h : History .standard s es t) (choice : Event.claim lane k n v ∈ es) : Installed t k v := by
  induction h with
  | nil => contradiction
  | cons issue rest ih =>
    rcases List.mem_cons.mp choice with same | later
    · rw [←same] at issue
      exact (rest.stable issue.claimed).1
    · exact ih later

theorem History.done (h : History .standard s es t) (choice : Event.reply lane k v ∈ es) : Installed t k v := by
  induction h with
  | nil => contradiction
  | cons issue rest ih =>
    rcases List.mem_cons.mp choice with same | later
    · rw [←same] at issue
      exact (rest.stable (issue.2 ▸ issue.1)).1
    · exact ih later

theorem Trace.same (cert : Certificate text mode) (h : Trace cert.kernel.claim (.free s) es (.free t))
    (left : Event.reply i k v ∈ es) (right : Event.reply j k w ∈ es) : v = w := by
  have serial := h.serial cert
  exact congrArg Banks.Pair.first ((serial.done left).symm.trans (serial.done right))

end Vive.C.Service.Runtime.Banking
