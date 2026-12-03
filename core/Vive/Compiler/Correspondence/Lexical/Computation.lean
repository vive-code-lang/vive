-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Shape
import Vive.Compiler.Correspondence.Regions

/-! An expression can request a call result after computing its arguments.
    Each event records the request and reply, including refusal. Replaying a
    prefix of replies exposes the next request without choosing its result. -/
namespace Vive.Compiler.Correspondence.Lexical
structure Event (α := UInt64) where
  name : String
  args : List α
  answer : Option (Packet α)
  deriving Repr, DecidableEq

inductive Computation (α : Type) where
  | done (out : α)
  | ask (name : String) (args : List UInt64) (next : Option Packet → Computation α)

namespace Computation

protected def bind (a : Computation α) (k : α → Computation β) : Computation β :=
  match a with
  | .done x => k x
  | .ask name args next => .ask name args (fun v => (next v).bind k)

instance : Monad Computation where
  pure := .done
  bind := Computation.bind

def thenSome (a : Computation (Option α)) (next : α → Computation (Option β)) :=
  a.bind (fun w => w.elim (.done none) next)

def asWord (c : Computation (Option (Packet α))) := c.bind fun x => .done (x.bind Packet.one)

def singleton (c : Computation (Option α)) := c.bind fun x => .done (Packet.atom x)

/-- The computation determines the exact argument words and their order
    at each request. The environment supplies its reply. -/
inductive Run : Computation α → List Event → α → Prop where
  | done : Run (.done a) [] a
  | ask (rest : Run (k out) trace a) : Run (.ask name args k) (⟨name,args,out⟩ :: trace) a

def action (f : α → Computation β) : Region Event α β := fun a => (f a).Run

@[simp] theorem run_done : Run (.done x) trace a ↔ trace = [] ∧ a = x := by
  constructor
  · intro r; cases r; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

def resume (m : Computation α) : List (Option Packet) → Computation α
  | [] => m
  | w :: xs =>
    match m with
    | .done a => .done a
    | .ask _ _ k => resume (k w) xs

@[simp] theorem done_resume : resume (.done a) xs = .done a := by cases xs <;> rfl

@[simp] theorem resume_append (xs ys) :
    resume c (xs ++ ys) = resume (resume c xs) ys := by
  induction xs generalizing c with
  | nil => simp [resume]
  | cons x xs ih => cases c <;> simp [resume,ih]

end Computation

inductive View (word α : Type) where
  | done (out : α) (rest : List (Option (Packet word)))
  | pending (name : String) (args : List word)

def View.map (w : word → word') (f : α → β) : View word α → View word' β
  | .done x rest => .done (f x) (rest.map (Option.map (List.map w)))
  | .pending n args => .pending n (args.map w)

def View.andThen (at_ : View word α) (next : α → List (Option (Packet word)) → View word β) : View word β :=
  match at_ with
  | .done x rest => next x rest
  | .pending n args => .pending n args

namespace Computation

def replay (c : Computation α) : List (Option Packet) → View UInt64 α
  | [] =>
    match c with
    | .done x => .done x []
    | .ask n args _ => .pending n args
  | w::rest =>
    match c with
    | .done x => .done x (w::rest)
    | .ask _ _ next => replay (next w) rest

@[simp] theorem done_replay : replay (.done x) ws = .done x ws := by cases ws <;> rfl

theorem replay_bind (c : Computation α) (k : α → Computation β) (xs) :
    (c.bind k).replay xs = (c.replay xs).andThen (fun a ys => (k a).replay ys) := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons x xs ih => cases c <;> first | rfl | exact ih _

theorem replay_done (eq : replay c replies = .done x rest) : resume c replies = .done x := by
  induction replies generalizing c with
  | nil => cases c <;> cases eq; rfl
  | cons h t ih =>
    cases c with
    | done _ => cases eq; rfl
    | ask _ _ _ => exact ih eq

theorem replay_pending (eq : replay c replies = .pending n args) :
    ∃ k, resume c replies = .ask n args k := by
  induction replies generalizing c with
  | nil => cases c <;> cases eq; exact ⟨_,rfl⟩
  | cons h t ih =>
    cases c with
    | done _ => cases eq
    | ask _ _ _ => exact ih eq

end Computation

end Vive.Compiler.Correspondence.Lexical
