-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Host

/-! The actual choices along a source provider path. Each condition applies at the reached host state, and a successful posting determines the next state against which later conditions are checked. A legal allocation supplies a fresh non-null handle. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

def legal (base : Table) (id_ : Option UInt64) := ∀ key, id_ = some key → base key = none ∧ key ≠ 0

def permits (base : Table) (actor : Nat) (q : Packet UInt64) (m : Shared.External) :=
  match q with
  | .create _ none => legal base m.key ∧ (m.key = none ∨ m.initialized = false)
  | .create _ (some id_) => m.key = some id_ ∧ m.initialized = true
  | .lock _ _ none => m.denied = true
  | .lock _ _ (some _) => m.denied = false ∧ m.actor = actor
  | .unlock .. => m.actor = actor
  | .release .. => True
  | .close _ none => m.observed.getD 0 ≠ 0
  | .close _ (some _) => m.observed.getD 0 = 0

def Provides (lib : Installed text) (e : Services) (base : Table) (actor : Nat) (h : Host) : List (Message UInt64) → Prop
  | [] => True
  | .local_ _ :: xs => Provides lib e base actor h xs
  | .raw q :: xs => permits base actor q (q.given e h) ∧ ∀ k, Issued lib e h q k → Provides lib e base actor k xs

def Post (text : String) (base : Table) (actor : Nat) (h : Table) (q : Packet UInt64) (k : Table) :=
  ∀ opts, permits base actor q opts → Shared.allowed h (q.request opts) ∧
    ∃ es, Shared.run text h (q.request opts) = some ⟨k,q.answer,es⟩

structure Store where
  mem : Memory
  table : Table

def State.store (s : State) := Store.mk s.mem s.host.heap

inductive Move (text : String) (base : Table) (actor : Nat) (policy : Core.RunPolicy) : Store → Message UInt64 → Store → Prop
  | local_ {op : Local UInt64} (ok : op.permitted policy m) : Move text base actor policy ⟨m,h⟩ (.local_ op) ⟨op.after_ policy m,h⟩
  | posted (reply : Post text base actor h pkt k) : Move text base actor policy ⟨m,h⟩ (.raw pkt) ⟨m,k⟩

inductive Steps (text : String) (base : Table) (actor : Nat) (policy : Core.RunPolicy) : Store → List (Message UInt64) → Store → Prop
  | nil : Steps text base actor policy a [] a
  | cons (one : Move text base actor policy a q u) (rest : Steps text base actor policy u xs v) :
      Steps text base actor policy a (q::xs) v

variable {base : Table}

theorem Steps.append (a : Steps t base actor pol i xs j) (b : Steps t base actor pol j ys k) :
    Steps t base actor pol i (xs++ys) k := by
  induction a with
  | nil => exact b
  | cons op _ ih => exact .cons op (ih b)

theorem Move.repeat_ (m : Move t base actor pol h op h) (n : Nat) :
    Steps t base actor pol h (List.replicate n op) h := by
  induction n with
  | zero => exact .nil
  | succ k ih => exact .cons m ih

theorem Steps.stream {host : State} (moves : Steps text base actor pol s xs t)
    (cur : host.store = s) (provided : Provides lib e base actor host.host xs) :
    ∃ k, Stream lib e pol host xs k ∧ k.store = t := by
  induction moves generalizing host with
  | nil => exact ⟨_,.nil,cur⟩
  | cons one _ ih =>
    rcases host with ⟨m,h⟩
    subst_vars
    cases one with
    | @local_ _ _ op ok =>
      obtain ⟨k,more,eq⟩ := ih (host := ⟨op.after_ pol m,h⟩) rfl provided
      exact ⟨k,.cons ⟨ok,rfl⟩ more,eq⟩
    | posted posts =>
      obtain ⟨legal_,_,ok⟩ := posts _ provided.1
      obtain ⟨host,reply,after_⟩ := issued lib (Shared.allowed_iff.mp legal_) ok
      obtain ⟨k,next,eq⟩ := ih (host := ⟨m,host⟩) (congrArg (Store.mk m) after_) (provided.2 _ reply)
      exact ⟨k,.cons (mid := ⟨m,host⟩) ⟨rfl,reply⟩ next,eq⟩

end Vive.C.Sync.Lock.Typed
