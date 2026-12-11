-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Host
import Vive.Core.Reference.Typing.Progress

/-! A successful host entry publishes its named results in declaration
    order. Each read in that publishing loop is defined on a typed
    return frame. Faults and refusals deliver their status directly. -/
namespace ViveProofs.HostEntry
open Vive.Core Reference
open Machine (Stop)
open FrameOccupancy.Composition (layout)

/-- Scalar slots that start vacant and become live on success, in declaration order. -/
def resultValues (d : Proc) (slots : Slots) : Result (List (String × UInt64)) :=
  ((vacantParams d.args.zipIdx).filter (fun (s, _) => d.liveOnExit true s)).mapM
    fun (s, i) => do return (s.name, ← readScalar slots i)

inductive Status (d : Proc) : Stop → Bool → List (String × UInt64) → Option String → Prop where
  | success (outputs : resultValues d slots = .ok xs) : Status d (.returned true slots) true xs none
  | refusal : Status d (.returned false slots) false [] none
  | fault : Status d (.fault msg) false [] (some msg)

/-- The host sees the machine's counts, ordered receipts and external byte
regions at the time it stopped. Only a success publishes scalar results. -/
structure Reported (graph : Checked) (d : Proc) (stop : Stop) (final : Memory)
    (report : RunReport) (regions : Array ByteArray) : Prop where
  status : Status d stop report.ok report.outputs report.fault
  attempts : report.allocationsAttempted = final.attempts
  issued : report.ownersCreated = final.owners
  released : report.ownersReleased = final.released
  held : report.elementsHeld = final.held
  external : regions = final.regions.drop graph.byteData.size

theorem Reported.fault_iff (h : Reported g d stop final report regions) :
    report.fault = some msg ↔ stop = .fault msg := by
  cases report
  cases h.status <;> simp

theorem scalar_result {s : Slot} {d : Proc} (entry : d.hostEntryResults (byteSlices := true) = .ok outputs)
    (hit : s ∈ d.args) (vacant : s.live = false) : s.ty.intDomain?.isSome ∨ s.ty = .boolean ∨ ∃ p, s.ty = .fp p := by
  unfold Proc.hostEntryResults at entry
  obtain ⟨_, _, entry⟩ := Result.bind_ok entry
  split at entry
  · rename_i valid
    simp only [Bool.and_eq_true, List.all_eq_true] at valid
    have allowed := valid.2 s hit
    cases h : s.ty <;> simp [vacant,h,Ty.isScalar,Ty.intDomain?] at allowed ⊢
  · split at entry <;> cases entry

private theorem scalar_read {s : Slot} (kind : s.ty.intDomain?.isSome ∨ s.ty = .boolean ∨ ∃ p, s.ty = .fp p)
    (cell : Typed.Payload rs s.ty live slots[i]!) (held : live) : ∃ n, readScalar slots i = .ok n := by
  obtain ⟨val, hit, shape⟩ := cell.get held
  have read : liveAt slots i = .ok val := by simp only [liveAt, ← CallInventory.value_eq_join, hit]
  have bits : ∃ raw, ObjectCodec.Carrier val raw := by
    rcases kind with integer | boolean | ⟨p,floating⟩
    · obtain ⟨_,domain⟩ := Option.isSome_iff_exists.mp integer
      rw [FrameOccupancy.Composition.layout_integer domain] at shape
      unfold FrameOccupancy.Composition.Layout.integer at shape
      split at shape <;> cases shape <;> exact ⟨_,by constructor⟩
    · rw [boolean] at shape
      cases shape
      exact ⟨_,.word⟩
    · rw [floating] at shape
      cases shape
      exact ⟨_,.fp⟩
  obtain ⟨raw,bits⟩ := bits
  exact ⟨raw,bits.read read⟩

private theorem traverse (xs : List α) (f : α → Result β) (valid : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨b, head⟩ := valid x (.head _)
    obtain ⟨bs, tail⟩ := ih (fun _ hit => valid _ (.tail _ hit))
    rw [List.mapM_cons, head]
    simp [tail, bind, Except.bind, pure, Except.pure]

theorem resultValues_ready {d : Proc} (header : d.hostEntryResults (byteSlices := true) = .ok outputs)
    (typed : Typed.Parameters rs d (d.liveOnExit true) slots) : ∃ words, resultValues d slots = .ok words := by
  apply traverse
  rintro ⟨s, i⟩ member
  obtain ⟨param, emit⟩ := List.mem_filter.mp member
  obtain ⟨arg, vacant⟩ := List.mem_filter.mp param
  have hit : d.args[i]? = some s := by simpa using (List.mk_mem_zipIdx_iff_getElem?.mp arg)
  obtain ⟨value, read⟩ := scalar_read (scalar_result header (List.mem_of_getElem? hit) (by simpa using vacant))
    (typed i s hit) emit
  exact ⟨(s.name, value), by simp [read, bind, Except.bind, pure, Except.pure]⟩

private theorem Status.report (h : Status d stop ok words fault_) (g : Checked) (m : Memory) :
    ∃ r regions, Reported g d stop m r regions :=
  ⟨⟨ok, words, m.attempts, m.owners, m.released, m.held, fault_⟩, _, h, rfl, rfl, rfl, rfl, rfl⟩

theorem report_ready {d : Proc} (header : d.hostEntryResults (byteSlices := true) = .ok outputs)
    (typed : Typed.Outcome g.records d (.ok (stop, mem))) : ∃ r regions, Reported g d stop mem r regions := by
  cases typed with
  | fault => exact Status.fault.report _ _
  | @returned ok _ _ payload =>
    cases ok with
    | false => exact Status.refusal.report _ _
    | true =>
      obtain ⟨words, read⟩ := resultValues_ready header payload
      exact (Status.success read).report _ _

end ViveProofs.HostEntry

