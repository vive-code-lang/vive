-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ReadJobs.Protocol
import Vive.Core.Reference.Library.Dialogue.ABI

/-! Observe the native requests of a checked worker client.
    The logical ABI preserves handles passed by value, including both
    responses to cancellation, and publishes only the promised outputs. -/
namespace Vive.Core.Reference.Library.ReadJobs

open Dialogue

def Client.bound (client : Client) (p : Checked) (q : CheckedProc) : Bool :=
  client.verified p q && decide (Issued p client.script)

theorem Client.history {client : Client} (cert : client.bound p q) (effects : Provider.Supplies p oracle Published) :
    Returned p (Provider.recording oracle emitted) q client.inputs e (host,[]) result m (last,xs) ↔
      Trace p oracle client.script e host xs result m last := by
  obtain ⟨checked,ports⟩ := Bool.and_eq_true_iff.mp cert
  exact Implements.external (Client.implements checked) (of_decide_eq_true ports) effects

structure Read where
  kind : UInt64
  value : UInt64
  deriving Repr, DecidableEq

inductive Event where
  | start (job : UInt64) (handle : Option UInt64)
  | cancel (handle : UInt64) (accepted : Bool)
  | join (handle : UInt64) (result : Option Read)
  deriving Repr, DecidableEq

def word? (slots : Slots) (i : Nat) : Option UInt64 :=
  match slots[i]! with | some (.word w) => some w | _ => none

def read? (slots : Slots) : Option Read := do return ⟨← word? slots 1,← word? slots 2⟩

/-- Decode the actual native operands and returned values. -/
def observe (x : Exchange) : Option Event := do
  let key ← word? x.inputs 0
  match x.name with
  | .external "vw_start" =>
    let value ← if x.ok then (word? x.outputs 1).map some else some none
    return .start key value
  | .external "vw_cancel" => return .cancel key x.ok
  | .external "vw_join" =>
    let value ← if x.ok then (read? x.outputs).map some else some none
    return .join key value
  | _ => none

def observed (xs : List Exchange) := xs.mapM observe

def pair (left right : Option Read) := do
  return (← left,← right)

/-- Completion of the two-job client. The journal identifies the
    first and second responses by their original handles. Cancellation
    of the first job can still be followed by a successful read. -/
inductive Jobs (first second : UInt64) : List Event → Option (Read × Read) → Prop
  | refused : Jobs first second [.start first none] none
  | alone : Jobs first second
      [.start first (some a),.start second none,.cancel a c,.join a r] none
  | both : Jobs first second
      [.start first (some a),.start second (some b),.cancel a c,.join a x,.join b y] (pair x y)

def result (first second : UInt64) : Option (Read × Read) → Machine.Stop
  | none => .returned false #[word first,word second,none,none,none,none]
  | some (x,y) => .returned true #[word first,word second,word x.kind,word x.value,word y.kind,word y.value]

def starts (xs : List Event) : List UInt64 := xs.filterMap fun | .start _ h => h | _ => none

def joins (xs : List Event) : List UInt64 := xs.filterMap fun | .join h _ => some h | _ => none

theorem Jobs.balance (history : Jobs first second xs out) : starts xs = joins xs := by
  cases history <;> rfl

theorem Jobs.once (history : Jobs first second xs out) (fresh : (starts xs).Nodup) :
    (joins xs).Nodup ∧ (h ∈ joins xs ↔ h ∈ starts xs) := by
  rw [← history.balance]
  exact ⟨fresh,Iff.rfl⟩

end Vive.Core.Reference.Library.ReadJobs
