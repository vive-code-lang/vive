-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ReadJobs.Events

/-! Every recorded run of the two-job client accounts for starts,
    cancellation and joins in the order actually seen by the worker
    provider. The public values are correlated with the two joins. -/
namespace Vive.Core.Reference.Library.ReadJobs

open Dialogue

variable {e : Env}

/-- Job status as observed at the native call boundary, including
    unsuccessful requests and successful reads following cancellation. -/
theorem completed (t : Trace p oracle Client.readJobs.script e host xs stop m last) :
    ∃ events out, observed xs = some events ∧ Jobs (scalar e 0 0) (scalar e 0 1) events out ∧
      stop = result (scalar e 0 0) (scalar e 0 1) out := by
  obtain ⟨a,_,_,_,_,step₁,next⟩ := began t
  cases a
  · obtain ⟨end_,rfl⟩ := ended next
    rw [step₁,end_]
    exact ⟨_,_,rfl,.refused,rfl⟩
  obtain ⟨b,_,_,_,_,step₂,next⟩ := began next
  cases b
  · obtain ⟨c,_,_,_,_,step₃,next⟩ := cancelled next
    simp only [ite_self] at next
    obtain ⟨ok,_,_,_,_,step₄,next⟩ := joined (l := 2) (i := 1) next
    simp only [ite_self] at next
    obtain ⟨end_,rfl⟩ := ended next
    rw [step₁,step₂,step₃,step₄,end_]
    exact ⟨_,_,rfl,.alone,rfl⟩
  obtain ⟨c,_,_,_,_,step₃,next⟩ := cancelled next
  simp only [ite_self] at next
  obtain ⟨left,_,_,_,_,step₄,next⟩ := joined (l := 2) (i := 1) next
  cases left
  all_goals obtain ⟨right,_,_,_,_,step₅,next⟩ := joined (l := 2) (i := 1) next
  all_goals cases right
  all_goals obtain ⟨end_,rfl⟩ := ended next
  all_goals rw [step₁,step₂,step₃,step₄,step₅,end_]
  all_goals exact ⟨_,_,rfl,.both,rfl⟩

abbrev pending (h : UInt64) : Option Value := some (.record [.word h])

def Client.arguments (a b : UInt64) : Client → Slots
  | .readStart => #[word a,none]
  | .readCancel => #[pending a,none]
  | .readJoin | .cancelAndJoin => #[pending a,none,none]
  | .readJobs => #[word a,word b,none,none,none,none]

def issued (job : UInt64) : Option UInt64 → Machine.Stop
  | none => .returned false #[word job,none]
  | some h => .returned true #[word job,pending h]

def retained (h : UInt64) : Bool → Machine.Stop
  | true => .returned true #[none,pending h]
  | false => .returned false #[pending h,none]

def taken : Option Read → Machine.Stop
  | none => .returned false #[none,none,none]
  | some r => .returned true #[none,word r.kind,word r.value]

/-- The complete lifecycle of each selected wrapper, including the
    actual values placed in the public output cells. -/
inductive Lifecycle (a b : UInt64) : Client → List Event → Machine.Stop → Prop
  | start : Lifecycle a b .readStart [.start a h] (issued a h)
  | cancel : Lifecycle a b .readCancel [.cancel a ok] (retained a ok)
  | join : Lifecycle a b .readJoin [.join a r] (taken r)
  | cancelAndJoin : Lifecycle a b .cancelAndJoin [.cancel a ok,.join a r] (taken r)
  | jobs (work : Jobs a b xs r) : Lifecycle a b .readJobs xs (result a b r)

theorem lifecycle {client : Client} (t : Trace p oracle client.script e host xs stop m last) :
    ∃ events, observed xs = some events ∧ Lifecycle (scalar e 0 0) (scalar e 0 1) client events stop := by
  cases client with
  | readJobs =>
    obtain ⟨_,_,eq,run,rfl⟩ := completed t
    exact ⟨_,eq,.jobs run⟩
  | readStart =>
    obtain ⟨ok,_,_,_,_,seen,next⟩ := began t
    cases ok <;> obtain ⟨end_,rfl⟩ := ended next <;> rw [seen,end_] <;> exact ⟨_,rfl,.start⟩
  | readCancel =>
    obtain ⟨ok,_,_,_,_,seen,next⟩ := cancelled t
    cases ok <;> obtain ⟨end_,rfl⟩ := ended next <;> rw [seen,end_] <;> exact ⟨_,rfl,.cancel⟩
  | readJoin =>
    obtain ⟨ok,_,_,_,_,seen,next⟩ := joined t
    cases ok <;> obtain ⟨end_,rfl⟩ := ended next <;> rw [seen,end_] <;> exact ⟨_,rfl,.join⟩
  | cancelAndJoin =>
    obtain ⟨_,_,_,_,_,cancel,next⟩ := cancelled t
    simp only [ite_self] at next
    obtain ⟨ok,_,_,_,_,join,next⟩ := joined next
    cases ok <;> obtain ⟨end_,rfl⟩ := ended next <;> rw [cancel,join,end_] <;> exact ⟨_,rfl,.cancelAndJoin⟩

abbrev sources (a b : UInt64) (m : Memory) (policy : RunPolicy) := Env.initial #[word a, word b] m policy

theorem Client.frame (client : Client) : (sources a b m policy).slots client.inputs = client.arguments a b := by
  cases client <;> rfl

theorem Client.realized {client : Client} (cert : client.bound p q) (abi : Provider.Supplies p oracle Published)
    (run : Provider.Execution p policy (Provider.recording oracle emitted) (Machine.frame q (client.arguments a b)) []
      m (host,[]) stop mem (last,xs)) :
    Trace p oracle client.script (sources a b m policy) host xs (visible q.decl.args.length stop) mem last := by
  apply (Client.history cert abi).mp
  refine ⟨stop,?_,rfl⟩
  rw [Client.frame]
  exact run

theorem Client.recorded {client : Client} (cert : client.bound p q) (abi : Provider.Supplies p oracle Published)
    (run : Provider.Execution p policy (Provider.recording oracle emitted) (Machine.frame q (client.arguments a b)) []
      m (host,[]) stop mem (last,xs)) :
    ∃ events, observed xs = some events ∧ Lifecycle a b client events (visible q.decl.args.length stop) :=
  lifecycle (Client.realized cert abi run)

end Vive.Core.Reference.Library.ReadJobs
