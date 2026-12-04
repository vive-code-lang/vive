-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Join.Process

/-!
# Exact accounting of pthread creation and join calls

The handles created at an address are the returned joins plus
the optional live handle. The issued joins are the returned
joins plus the optional pending request. On any worker return
all three ordered lists are identical.
-/
namespace Vive.C.Service.Body.Scheduling.Threads.Join

def born (a : Action) := (arrival .frame a).toList.filter Lease.parallel

def ended_ (a : Action) := (retired a).toList.filter Lease.parallel

theorem Slot.created_finish (s : Slot) (a : Action) :
    (s.finish a).created = s.created ++ born a := by
  cases a <;> simp [finish,born,arrival] <;> split <;> simp_all

theorem Slot.returned_finish (s : Slot) (a : Action) :
    (s.finish a).returns = s.returns ++ ended_ a := by
  cases a <;> simp [finish,ended_,retired] <;> split <;> simp_all

def Slot.accounted (s : Slot) (at_ : Option Entry) := s.created = s.returns ++ outstanding .frame at_

theorem Slot.accounts (ok : Slot.accounted v x) (valid : Action.valid a x y) (live : a.fatal = false) :
    (v.finish a).accounted y := by
  have next_ := congrArg (List.filter Lease.parallel) (Action.balance valid live .frame)
  simp only [List.filter_append] at next_
  change outstanding .frame x ++ born a = ended_ a ++ outstanding .frame y at next_
  unfold Slot.accounted at *
  rw [created_finish,returned_finish,ok,List.append_assoc,next_,List.append_assoc]

def Accounted (b : Book) (s : State) := ∀ p, (b p).accounted (atPath s p)

theorem Accounted.ask (ok : Accounted b s) : Accounted (request b p h) s := by
  intro q
  unfold request
  split <;> exact ok q

theorem Accounted.more (ok : Accounted b s) (step : Follows defs s e t) (normal : t.1 ≠ .exit 70) :
    Accounted (next b e) t := fun p => Slot.accounts (ok p) (step.leases p) (Event.safe (safe step normal))

theorem Process.accounts (run : Process defs cfg main pick k s b) (ok : Rules defs cfg main pick) (normal : s.1 ≠ .exit 70) :
    Accounted b s := by
  induction run with
  | boot => intro p; rw [just_started]; rfl
  | call _ _ _ ih => exact (ih normal).ask
  | effect prev live ran _ ih =>
    have prior := ih (fun bad => by rw [bad] at live; cases live)
    exact prior.more (ok _ _ _ prev.projects live ran) normal
  | stopped _ _ ih => exact ih normal

theorem Process.allJoined (run : Process defs cfg main pick k s b) (ok : Rules defs cfg main pick) (term : s.1 = .done c l) (p : Path) :
    (b p).waiting = none ∧ (b p).created = (b p).calls ∧ (b p).calls = (b p).returns := by
  obtain ⟨none_,same⟩ := run.finished ok term p
  have done_ := run.accounts ok (by simp [term]) p
  rw [ended (s := s) (by rw [term]; rfl)] at done_
  exact ⟨none_,by simpa [Slot.accounted,outstanding,owing,same] using done_,same⟩

end Vive.C.Service.Body.Scheduling.Threads.Join
