-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.State

/-!
# Installation of a marked owner

An accepted binding records its source name and nominal type, the
selected finalizer and policy, and the previously pending terminals.
The receipt holds the current values in this visit of the caller.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Core Reference

structure Receipt where
  binding : Surface.Token
  ty : Surface.Ty
  newest : Held
  earlier : List Held

def Enrollment.receipt (m : Enrollment) (env : Tape) : Receipt :=
  ⟨m.name,m.ty,m.duty.held env,m.prior.map (·.held env)⟩

theorem Enrollment.fromReply {env : Tape} {m : Enrollment} (source : m.duty.owner = .reply index slot)
    (seen : env.calls[index]? = some r) : (m.receipt env).newest.owner = r.returned[slot]! := by
  simp [receipt,Duty.held,source,Atom.value,seen]

def State.adopt (s : State) (name : Surface.Token) (ty : Surface.Ty) (d : Duty) : State :=
  let key := name.toSite.key
  ({s with pending := (key,marked ty d) :: s.pending} : State).bind name (.owner key)

def enrollment (s : State) (name : Surface.Token) (ty : Surface.Ty) (d : Duty) : Enrollment := ⟨name,ty,d,s.terminals⟩

theorem installed (s : State) (name : Surface.Token) (ty : Surface.Ty) (d : Duty) :
    (s.adopt name ty d).terminals = d :: s.terminals ∧
      (s.adopt name ty d).duties = s.loans.map Duty.release ++ d :: s.terminals := by
  exact ⟨rfl,rfl⟩

theorem own_installs (s : State) (name : Surface.Token) (ty : Surface.Ty) (d : Duty)
    (fresh : s.pending.lookup name.toSite.key = none) :
    (own name ty d).run s k = .enroll (enrollment s name ty d) (k () (s.adopt name ty d)) := by
  simp [own, acquire, current, changeState, bindName, enroll, fresh, enrollment, State.adopt, bind, pure]

/-- The successful payload moves from its provisional home into
the marked binding exactly once. The selected policy and finalizer
travel with that same value. -/
theorem adoptValue_installs (held : s.pending.lookup key = some o) (kind : o.ty = ty)
    (fresh : (s.remove key).pending.lookup name.toSite.key = none) :
    let d := Duty.mk o.owner finish pol
    (adoptValue name ty finish pol (.owner key)).run s k =
      .enroll (enrollment (s.remove key) name ty d) (k () ((s.remove key).adopt name ty d)) := by
  simp only [adoptValue,give,bind,held,kind,↓reduceIte]
  exact own_installs (s.remove key) name ty _ fresh

theorem adoptValue_source {s : State} (valid : ∀ why, (adoptValue name ty finish pol value).run s k ≠ .unsupported why) :
    ∃ key o, value = .owner key ∧ s.pending.lookup key = some o ∧ o.ty = ty ∧
      (s.remove key).pending.lookup name.toSite.key = none := by
  cases value <;> try exact (valid _ rfl).elim
  case owner key =>
    cases hit : s.pending.lookup key with
    | none =>
      exact (valid "owner was already transferred" (by simp [adoptValue,give,bind,hit])).elim
    | some o =>
      by_cases kind : o.ty = ty
      · cases prior : (s.remove key).pending.lookup name.toSite.key with
        | none => exact ⟨key,o,rfl,hit,kind,prior⟩
        | some _ =>
          exact (valid "duplicate acquisition" (by
            simp [adoptValue,give,bind,hit,kind,own,acquire,prior,current,missing])).elim
      · exact (valid "returned owner has a different nominal type" (by simp [adoptValue,give,bind,hit,kind])).elim

theorem receipt_stack (s : State) (name : Surface.Token) (ty : Surface.Ty) (d : Duty) (env : Tape) :
    let receipt := (enrollment s name ty d).receipt env
    (s.adopt name ty d).terminals.map (·.held env) = receipt.newest :: receipt.earlier := by
  rw [(installed s name ty d).1]
  rfl

inductive Event where
  | reply (value : Exchange)
  | adopted (value : Receipt)

def actions (es : List Event) := es.filterMap fun e => match e with
  | .reply r => some r
  | .adopted _ => none

inductive Recorded (env : Tape) : Script → List Event → Exit → Prop where
  | stop : Recorded env (.stop stop grants) [] stop
  | phase : Recorded env (.phase p site xs round) [] (.enter site xs (fun ps => (round ps).protocol p 0))
  | call (target : reply.name = name) (args : Fits env inputs reply.args)
      (more : Recorded env (next reply.ok) events stop) : Recorded env (.call name inputs next) (.reply reply :: events) stop
  | test {t : Test} (value : t.value env = some bit) (more : Recorded env (next bit) events stop) :
      Recorded env (.test t next) events stop
  | enroll (more : Recorded env next events stop) :
      Recorded env (.enroll mark next) (.adopted (mark.receipt env) :: events) stop

theorem Evaluates.records {stop : Exit} (eval : Evaluates env script calls stop) : ∃ events, Recorded env script events stop ∧ actions events = calls := by
  induction eval with
  | stop => exact ⟨[],.stop,rfl⟩
  | phase => exact ⟨[],.phase,rfl⟩
  | call n args _ ih =>
    obtain ⟨es,rest,eq⟩ := ih
    exact ⟨_,.call n args rest,congrArg (List.cons _) eq⟩
  | test bit _ ih =>
    obtain ⟨es,rest,eq⟩ := ih
    exact ⟨es,.test bit rest,eq⟩
  | enroll _ ih =>
    obtain ⟨es,rest,eq⟩ := ih
    exact ⟨_,.enroll rest,eq⟩

end Vive.Compiler.Correspondence.Marked.Body
