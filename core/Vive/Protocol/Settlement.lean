-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Protocol.Transaction

/-! Transaction request histories. After a lost acknowledgment the
    environment knows whether the submit was delivered. The caller must
    reconcile before it can submit again, abandon or issue a receipt.
    A poll reports a cancellation request while ownership is pending. -/
namespace Vive.Interface.Settlement

/-- The uncertain state records an external fact that the process
    can learn by reconciliation. -/
inductive Session where
  | fresh
  | uncertain (delivered : Bool)
  | committed
  | abandoned
  | settled (result : Outcome)
  deriving DecidableEq, Repr

inductive Request where
  | submit (delivered acknowledged : Bool)
  | reconcile
  | abandon
  | finish (result : Outcome)
  | poll (cancel : Bool)
  deriving DecidableEq, Repr

/-- One request in the service history. Reconciliation excludes any
    future delivery of a negatively resolved attempt. -/
def Session.next? (s : Session) : Request → Option Session
  | .poll _ => some s
  | .submit delivered ack => match s with
    | .fresh => some (if delivered && ack then .committed else .uncertain delivered)
    | _ => none
  | .reconcile => match s with
    | .uncertain delivered => some (if delivered then .committed else .fresh)
    | _ => none
  | .abandon => match s with
    | .fresh => some .abandoned
    | _ => none
  | .finish result => match s, result with
    | .committed, .applied | .abandoned, .unapplied => some (.settled result)
    | _, _ => none

def Session.follow (s : Session) (history : List Request) := history.foldlM Session.next? s

def Session.ty : Session → ProtocolLibrary.Ty
  | .fresh => .live .fresh
  | .uncertain _ => .live .uncertain
  | .committed => .live .committed
  | .abandoned => .live .abandoned
  | .settled _ => .settled

def Session.store (id : Nat) : Session → ProtocolLibrary.Global
  | .fresh | .uncertain false | .abandoned => {}
  | .uncertain true | .committed => {applied := 1}
  | .settled .applied => ⟨1,[⟨id,.finish⟩]⟩
  | .settled .unapplied => ⟨0,[⟨id,.abort⟩]⟩

def request : ProtocolLibrary.Op → ProtocolLibrary.Event → Option Request
  | .invoke a, env => env.network.map fun response => match a with
    | .submit => .submit response.delivered response.ack
    | .reconcile => .reconcile
    | .abandon => .abandon
  | .finish result, _ => some (.finish result)
  | .poll, env => some (.poll env.cancel)

variable {id : Nat}

def Session.handle (id : Nat) : Session → Option Nat
  | .settled _ => none
  | _ => some id

private theorem identity {s : Session} (ready : ProtocolLibrary.Fits id true s.ty x (s.store id)) :
    x = s.handle id := by
  cases s <;> exact ready.2.1

/-- An accepted concrete request takes exactly one grammar edge,
    preserving the erased store and the declared phase at the next
    program point. -/
theorem Session.advance {s : Session} {op : ProtocolLibrary.Op}
    (ready : ProtocolLibrary.Fits id true s.ty x (s.store id))
    (permit : ProtocolLibrary.primRule op s.ty = some arms)
    (branch : Language.pick arms b = some t)
    (taken : ProtocolLibrary.effect op x (s.store id) env = some (.next b y g)) :
    ∃ e f, request op env = some e ∧ s.next? e = some f ∧ t = f.ty ∧ g = f.store id := by
  have loc := identity ready
  subst x
  cases op with
  | poll =>
    cases permit
    cases taken
    simp [Language.pick] at branch
    exact ⟨_,s,rfl,by simp [next?],branch.symm,rfl⟩
  | invoke a =>
    obtain ⟨network,cancel⟩ := env
    cases network with
    | none => cases s <;> cases taken
    | some net =>
      obtain ⟨deliver,ack⟩ := net
      cases s <;> cases a <;> cases permit
      case uncertain.reconcile.refl delivered =>
        cases delivered <;> cases taken <;> cases branch <;> exact ⟨_,_,rfl,rfl,rfl,rfl⟩
      all_goals cases deliver <;> cases ack <;> cases taken <;> cases branch
      all_goals exact ⟨_,_,rfl,rfl,rfl,rfl⟩
  | finish result =>
    cases s <;> cases result <;> cases permit <;> cases taken <;> cases branch
    all_goals exact ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem waiting (h : ProtocolLibrary.effect op x g env = some .wait) : request op env = none := by
  cases op with
  | poll => cases h
  | finish result => cases x <;> cases h
  | invoke action =>
    obtain ⟨network,cancel⟩ := env
    cases network with
    | none => rfl
    | some n => cases x <;> cases action <;> cases h

@[simp] theorem Session.poll (s : Session) : s.next? (.poll b) = some s := by simp [next?]

theorem polls (s : Session) (bs : List Bool) :
    s.follow (bs.map Request.poll ++ rest) = s.follow rest := by
  induction bs with
  | nil => rfl
  | cons head tail ih => simpa [Session.follow,List.foldlM] using ih

/-- Even an undelivered submit cannot be retried blindly. After any
    sequence of cancellation polls, only reconciliation can advance an
    uncertain attempt. -/
theorem uncertain {flags : List Bool} (taken : (Session.uncertain delivered).follow (flags.map Request.poll ++ cmd::rest) = some final) :
    cmd = .reconcile ∨ ∃ c, cmd = .poll c := by
  rw [polls] at taken
  cases cmd with
  | poll c => exact .inr ⟨c,rfl⟩
  | reconcile => exact .inl rfl
  | submit | abandon | finish => cases delivered <;> cases taken

end Vive.Interface.Settlement
