-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Program
import Vive.C.Scalar.Foreign.Stage

/-! A call into a synchronous provider suspends a C machine
until it receives one response. Its host state is threaded through
each query. Private C storage belongs to the suspended machine. -/
namespace Vive.C.Scalar.Foreign

structure Query (α : Type := Program.State) (A : Type := Words) (R : Type := Reply) where
  symbol : String
  arguments : A
  resume : R → α

inductive BlockEffect (α : Type := Program.State) (A : Type := Words) (R : Type := Reply) where
  | pure (next : α)
  | query (q : Query α A R)

inductive Step (host : Host σ A R) (action : BlockEffect α A R) (state : σ) : α → σ → Prop where
  | pure (ran : action = .pure next) : Step host action state next state
  | query (req : action = .query q) (reply : host q.symbol q.arguments state r final) :
      Step host action state (q.resume r) final

abbrev Service (σ : Type) (A : Type := Words) (R : Type := Reply) := String → A → σ → R × σ
def responses (service : Service σ A R) : Host σ A R := fun sym args s r t => service sym args s = (r,t)

def BlockEffect.run (provider : Service σ A R) (st : σ) : BlockEffect α A R → α × σ
  | .pure next => (next,st)
  | .query q =>
    let (r,state) := provider q.symbol q.arguments st
    (q.resume r,state)

/-- A terminal state has no next effect. Each provider transaction
counts as one caller instruction. -/
abbrev Dispatch (α : Type) (A : Type := Words) (R : Type := Reply) := α → Option (BlockEffect α A R)

def drive (move : Dispatch α A R) (service : Service σ A R) : Nat → α × σ → α × σ
  | 0,p => p
  | n+1,(s,h) =>
    match move s with
    | none => (s,h)
    | some effect_ => drive move service n (effect_.run service h)

inductive Trace (move : Dispatch α A R) (host : Host σ A R) : α → σ → α → σ → Prop where
  | refl : Trace move host s h s h
  | step (issued : move s = some effect_) (taken : Step host effect_ h next state)
      (tail : Trace move host next state end_ final) : Trace move host s h end_ final

end Vive.C.Scalar.Foreign
