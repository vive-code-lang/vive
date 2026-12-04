-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition.Order

/-!
# Reading the source reservations at a pending call

The lexical reader can expose its held bindings at a procedure
request. The public reply names and outcome bits determine which
continuations to visit. Tests use the public inputs and the
earlier supplied values. The terminal request gives the exact
values of the lexical reservations in their source order.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition

open Core Reference Marked
open Paths (Focus Location Event Active)
open Interruption (Pending Origin Stack)
variable {g : Checked} {ctx : Session g σ} {p : Program}


private def grants (roles : List Body.Parameter) (saved : Surface.SiteMap Body.Grant) :=
  roles.reverse.filterMap fun r => do
    let value ← saved[r.token.toSite.key]?
    if value.borrowed then none else some value.value

private def bindings (remaining : List Duty) (loans : List Atom) :=
  (remaining.map Duty.owner ++ loans).zipIdx.map fun (v,i) => Binding.mk i v

/-- Each cleanup consumes the newest duty. The rest belong to the
    caller until the next finalizer is requested. -/
private def pending (loans : List Atom) : List Duty → Protocol
  | [] => .returns false []
  | d :: tail => .call d.finish.name (bindings tail loans) (fun _ => pending loans tail)

private def duties (loans : List Atom) (known_ : List Duty) : Marked.Unwind → Protocol
  | .done => pending loans known_.reverse
  | .one d tail => duties loans (d :: known_) tail
  | .test pred k => .test pred (fun b => duties loans known_ (k b))
  | .unsupported e => .unsupported e

private def held (roles : List Body.Parameter) : Body.Script → Protocol
  | .enroll _ rest => held roles rest
  | .call key xs k => .call key xs (fun b => held roles (k b))
  | .test pred k => .test pred (fun b => held roles (k b))
  | .stop (.cleanup _ _ todo _) gs => pending (grants roles gs) todo
  | .stop (.unwind _ _ work) gs => duties (grants roles gs) [] work
  | .stop (.success ..) _ | .stop (.output ..) _ => .returns false []
  | _ => .unsupported "requires a direct lexical path to the pending request"

def survey (p : Program) (caller : String) : Option Protocol := do
  let src ← p.source caller
  let frame ← (Body.interface src).toOption
  let body ← (Body.suspensions src p.records).toOption
  return held (loans src frame) body.script

def read (wanted : Target) (here : Tape) : Protocol → List Exchange → Option (List (Option Value))
  | .call t xs _, [] => if wanted = t then some (xs.map (fun b => b.value.value here)) else none
  | .call t _ k, r :: rs =>
    if r.name = t then read wanted ⟨here.initial,here.calls ++ [r]⟩ (k r.ok) rs else none
  | .test t k, rs => (t.value here).bind (fun b => read wanted here (k b) rs)
  | _, _ => none

def collect (p : Program) (caller : String) (env : Tape) (target : Target) :=
  (survey p caller).bind (fun plan => read target ⟨env.initial,[]⟩ plan env.calls)

def lexical (p : Program) : Order :=
  fun caller env target _ => ((collect p caller env target).getD []).filterMap id

def slots (indices : List Nat) (xs : Slots) := indices.map (xs[·]!)

def assign (indices : List Nat) (values : List Binding) :=
  indices.zipWith (fun (i : Nat) (v : Binding) => Binding.mk i v.value) values

def possible (width : Nat) (prior : List Projection) (indices : List Nat) (values : List Binding) :=
  indices.length = values.length ∧ values.all (fun b => visible width prior b.value) = true

instance : Decidable (possible width prior indices vs) := by unfold possible; infer_instance

/-- Ask the local validator to look at the caller's own retained
    cells, in the order visited by physical unwinding. -/
def watch (wanted : Target) (indices : List Nat) (roles : Responses) (width : Nat) (prior : List Projection) : Protocol → Protocol
  | .call t bs k =>
    if wanted = t ∧ indices.length = bs.length then
      if possible width prior indices bs then .returns true (assign indices bs) else .unsupported "incompatible held slots"
    else .call t [] (fun b => watch wanted indices roles width (prior ++ [roles t]) (k b))
  | .test t k =>
    if available width prior t then .test t (fun b => watch wanted indices roles width prior (k b))
    else .unsupported "test outside the public history"
  | .returns .. => .returns false []
  | _ => .unsupported "requires a direct path to the pending request"

variable {roles : Responses} {width : Nat} {past future : List Exchange}

private theorem terms {vs : List Binding} (fit : Fits ⟨base,past⟩ (assign indices vs) values)
    (ok : possible width (ranges roles past) indices vs) :
    vs.map (fun b => b.value.value (initial width roles base past)) = slots indices values := by
  induction indices generalizing vs with
  | nil => cases vs <;> simp_all [slots,possible]
  | cons i rest ih =>
    cases vs with
    | nil => simp [possible] at ok
    | cons v vs =>
      obtain ⟨len,pub⟩ := ok
      obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp pub
      have got := same (s := base) (future := []) one
      simp only [List.append_nil] at got
      have head := fit (Binding.mk i v.value) (.head _)
      have more := ih (vs := vs) (fun b h => fit b (.tail _ h)) ⟨Nat.succ.inj len,tail⟩
      change _ :: _ = _ :: _
      exact congr (congrArg List.cons (got.trans head.symm)) more

private theorem test {t : Test} (go : available width (ranges roles past) t) :
    t.value (initial width roles base past) = t.value ⟨base,past ++ future⟩ := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp go
  simp only [Test.value,Atom.word?,same (future := future) l,same (future := future) r]

theorem observed {plan : Protocol} (seen : Allows ⟨base,past ++ future⟩ (.returned true xs)
    (watch target indices roles width (ranges roles past) plan) future) :
    read target (initial width roles base past) plan (future.map (project roles)) = some (slots indices xs) := by
  induction plan generalizing past future with
  | free | unsupported | enter | again | returns => cases seen
  | test pred k ih =>
    by_cases h : available width (ranges roles past) pred
    · simp only [watch,if_pos h] at seen
      cases seen with
      | test answer rest => simp [read,test (future := future) h,answer,ih _ rest]
    · simp [watch,h] at seen
      cases seen
  | call t bs k ih =>
    by_cases yes : target = t ∧ indices.length = bs.length
    · by_cases valid : possible width (ranges roles past) indices bs
      · simp only [watch,if_pos yes,if_pos valid] at seen
        cases seen with
        | returns h => simpa [read,yes.1] using (terms (by simpa only [List.append_nil] using h) valid)
      · simp [watch,yes,valid] at seen
        cases seen
    · simp only [watch,if_neg yes] at seen
      cases seen with
      | @call _ _ _ _ _ tail reply key _ rest =>
        have next := ih reply.ok (past := past ++ [reply]) (future := tail) (by simpa [ranges,key] using rest)
        simpa [read,project,key,initial] using next

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Disposition
