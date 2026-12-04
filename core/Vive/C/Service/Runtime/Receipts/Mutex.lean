-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Receipts.Prepared
import Vive.C.Service.Runtime.Receipts.Collect

/-!
# Linearizing appends through the runtime's tail pointer

Preparation writes a fresh private node. The mutex protects the
link store and cursor update. Once linked, the logical cursor
advances immediately and the next physical store catches up.
The returned journal records exactly the append order.
-/
namespace Vive.C.Service.Runtime.Receipts

private def remove (ws : Waiters) (i : Nat) : Waiters := fun k => if k = i then none else ws k

inductive Step (kernel : Kernel) : Machine → Option (Node Tag) → Machine → Prop
  | prepare (tag : Tag) (fresh : m.log.pool.fresh i) : Step kernel m none (m.place kernel i tag)
  | enter (waiting : ws i = some tag) : Step kernel ⟨s,ws,.free⟩ none ⟨s,ws,.held i⟩
  | link (waiting : ws i = some tag) :
      Step kernel ⟨s,ws,.held i⟩ (some ⟨i,tag⟩) ⟨s.attach i,remove ws i,.linked i⟩
  | move : Step kernel ⟨s,ws,.linked i⟩ none ⟨s.move i,ws,.written i⟩
  | leave : Step kernel ⟨s,ws,.written i⟩ none ⟨s,ws,.free⟩

theorem Step.next (cert : Certificate src) (step : Step cert.code s e t) (valid : Valid s xs) :
    Valid t (xs ++ e.toList) := by
  cases step with
  | prepare val fresh =>
    simpa using valid.placed cert fresh val
  | link wait =>
    rename_i ws tag s i
    obtain ⟨writes,pending⟩ := valid
    refine ⟨writes.linked (pending _ _ wait),?_⟩
    intro index value h
    simp only [remove] at h
    split at h
    · contradiction
    · rename_i ne
      exact (pending _ _ h).kept (y := ⟨i,tag⟩) ne
  | enter | move | leave =>
    simp only [Option.toList,List.append_nil]
    exact ⟨valid.writes,valid.pending⟩

inductive Trace (kernel : Kernel) : Machine → List (Node Tag) → Machine → Prop
  | nil : Trace kernel s [] s
  | cons (one : Step kernel s emitted t) (next : Trace kernel t rest z) : Trace kernel s (emitted.toList ++ rest) z

theorem Trace.next (cert : Certificate src) (trace : Trace cert.code s es t) (valid : Valid s xs) :
    Valid t (xs ++ es) := by
  induction trace generalizing xs with
  | nil => simpa using valid
  | cons one _ ih => simpa only [List.append_assoc] using ih (one.next cert valid)

def Machine.init := Machine.mk {} (fun _ => none) .free

theorem Trace.recorded (cert : Certificate src) (trace : Trace cert.code Machine.init events ⟨s,waiting,.free⟩) :
    Rep s events := by
  have start : Valid Machine.init [] := ⟨initial,fun _ _ h => by cases h⟩
  exact (trace.next cert start).writes

theorem Trace.collected (cert : Certificate src)
    (trace : Trace cert.code Machine.init events ⟨s,fun _ => none,.free⟩)
    (ready : Available cert.code alloc rows events) :
    ∃ out, drain cert.code alloc rows s.pool events.length = .ok (Service.collect rows (events.map Node.payload),out) ∧
      Freed s.pool out events :=
  cert.collected (trace.recorded cert) ready (Nat.le_refl _)

end Vive.C.Service.Runtime.Receipts
