-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Semantics
import Vive.Core.Reference.Provider.Environment

/-! Frame occupancy follows the concrete preflight into the selected
    callback. The callback's declared exit masks keep its first slot
    live and the returned frame covers all state arguments. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference FrameOccupancy
variable {k : Kind} {n : Nat} {oracle : Provider.Oracle σ}

theorem Direct.history (path : Direct q policy n x y)
    (prior : Provider.History g policy supplied q start x.pc x.slots) :
    Provider.History g policy supplied q start y.pc y.slots := by
  induction path with
  | nil => exact prior
  | jump op _ ih => exact ih (.jump prior op)
  | step op ran _ ih => exact ih (.op prior op ran)

theorem Call.target (call : Call b p q) : p.findProc? call.name = some call.handler := by
  have found := call.found
  unfold Machine.findProc at found
  split at found <;> cases found; assumption

theorem Keeps.live (h : Keeps q n) (slots : Composition.Returned q.decl args ok out) :
    (∃ v, liveAt out 0 = .ok v) ∧ n+1 ≤ out.size := by
  constructor
  · have seen := h.2
    obtain ⟨f,first,both⟩ : ∃ f, q.decl.args[0]? = some f ∧ (q.decl.liveOnExit true f && q.decl.liveOnExit false f) = true := by
      cases h : q.decl.args[0]? with
      | none => simp [h] at seen
      | some f => exact ⟨f,rfl,by simpa [h] using seen⟩
    have value := slots.present 0 f first
    have side : q.decl.liveOnExit ok f = true := by
      obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp both
      cases ok <;> assumption
    obtain ⟨v,present⟩ := Option.isSome_iff_exists.mp (value.trans side)
    exact ⟨v,by rw [liveAt,present]⟩
  · simp [slots.size,Proc.slots,h.1]

theorem Worker.live (w : Worker k n p q) (u : Given (Available k n))
    (cert : Composition.Certificate source p name hosted) (found : p.findProc? name = some q)
    (inputs : Composition.Inputs p.records q.decl (u.x.args n))
    (supply : Provider.Supplies p oracle (Composition.Supply p.records)) : w.Live u oracle host := by
  let c := w.call
  have current : Provider.Current p u.x.policy (Composition.Supply p.records) q (entrySlots q (u.x.args n))
      ((c.paused u).frame q) [] := ⟨_,.root,(c.before u).history .entry⟩
  obtain ⟨handler⟩ := cert.forChild found inputs current c.site c.target (by simp [c.ordinary])
  have call := cert.called found inputs current c.site c.found (c.prepare u)
  intro ok slots m final ran
  have output := Provider.responds handler c.target supply _ _ _ _ _ _ _ call.typed ran
  exact w.keeps.live output.returned

def Worker.behavior (w : Worker k n p q) (x : Input) (kind : x.owner.kind = k) (valid : x.owner.Well)
    (oracle : Provider.Oracle σ) (host : σ) (out : Machine.Stop) (m : Memory) (final : σ) :=
  if hit : x.read.isSome then Response w (x.given kind valid hit) oracle host out m final
  else Refusal k q x n host out m final

/-- Projecting an execution to the public slots gives exactly the
    source operation. A refused selection has no handler. A present
    selection has one handler invocation, including its host effects. -/
theorem Worker.correct (w : Worker k n p q) (x : Input) (kind : x.owner.kind = k) (valid : x.owner.Well)
    (cert : Composition.Certificate source p name hosted) (found : p.findProc? name = some q)
    (inputs : Composition.Inputs p.records q.decl (x.args n))
    (supply : Provider.Supplies p oracle (Composition.Supply p.records)) :
    Public p q oracle x n host out m final ↔ w.behavior x kind valid oracle host out m final := by
  unfold behavior
  split
  · rename_i hit
    let u : Given (Available k n) := x.given kind valid hit
    exact w.responds u (w.live u cert found inputs supply)
  · rename_i absent
    exact w.miss.execution (x.given kind valid (Bool.eq_false_iff.mpr absent))
      (fun _ hit => discarded_live inputs hit)

end Vive.Compiler.Correspondence.ResidentEdit
