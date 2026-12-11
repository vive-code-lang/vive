-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.Library.Adapter.State
import Vive.C.Objects.Managed.Symbolic.Bounds

namespace Vive.Core.Native.ObjectC.Managed.Symbolic
open Reference
open C.Objects.Managed.Symbolic (Env Above)

abbrev Template := Library.Adapter.Template Nat Value
abbrev Atom := Library.Adapter.Symbol Nat Value
abbrev Number := Library.Adapter.Number Nat

def world (e : Env) : Library.Adapter.Env Nat Value :=
  {scalar := e,object := id,policy := {},memory := fun _ => {}}

abbrev slots (e : Env) := (world e).slots
abbrev val (e : Env) := (world e).value
abbrev num (e : Env) := (world e).number

def atom : Value → Atom
  | .word n => .word (.lit n)
  | x => .object x

theorem concrete : val e (atom x) = some x := by cases x <;> rfl

def write (s : Template) (i : Nat) (v : Value) := s.set! i (atom v)
def clear (s : Template) (i : Nat) := s.set! i .vacant

theorem set : slots e (s.set! i v) = (slots e s).set! i (val e v) := (world e).put _ _ _

theorem written : slots e (write s i x) = (slots e s).set! i (some x) := by rw [write,set,concrete]

theorem cleared : slots e (clear s i) = (slots e s).set! i none := set

abbrev Seen (obs : Env → Result α) := {x : α // ∀ e,obs e = .ok x}

def live (s : Template) (i : Nat) : Option (Seen (fun e => liveAt (slots e s) i)) :=
  match h : s[i]? with
  | some (.object x) => some ⟨x,fun e => (world e).live h rfl⟩
  | some (.word (.lit n)) => some ⟨.word n,fun e => (world e).live h rfl⟩
  | _ => none

abbrev Read (s : Template) (a : Arg) := {n : Number // ∀ e,readArg (slots e s) a = .ok (num e n)}

def number (s : Template) (a : Arg) : Option (Read s a) :=
  match h : s.number? a with
  | none => none
  | some v => some ⟨v,fun e => (world e).arg h⟩

def fixed (s : Template) (a : Arg) : Option (Seen fun e => readArg (slots e s) a) := do
  let ⟨.lit n,h⟩ ← number s a | none
  return ⟨n,h⟩

abbrev ReadThrough (i : Nat) (read : Slots → Result α) := ∀ s t, liveAt s i = liveAt t i → read s = read t

/-- Compute a concrete observation from a slot already known uniformly
    across the symbolic input class. -/
def observe (s : Template) (i : Nat) (op : Slots → Result α) (at_ : ReadThrough i op) :
    Option (Seen fun e => op (slots e s)) := do
  let ⟨_,eqn⟩ ← live s i
  let rep := (fun _ => 0 : Env)
  match h : op (slots rep s) with
  | .error _ => none
  | .ok x => some ⟨x,fun e => (at_ _ _ ((eqn e).trans (eqn rep).symm)).trans h⟩

def length (s : Template) (i : Nat) :=
  observe s i (fun xs => readLength xs i) (fun _ _ h => readLength_congr h)

def buffer (s : Template) (i : Nat) :=
  observe s i (fun xs => readBuffer xs i) (by intro s t h; simp only [readBuffer, *])

def compact (s : Template) (i : Nat) :=
  observe s i (fun xs => readCompact xs i) (by intro s t h; simp only [readCompact, *])

def place (s : Template) (i : Nat) (path : PlacePath) :=
  observe s i (fun xs => readPlace xs i path) (by intro s t h; simp only [readPlace,readRoot, *])

def fields (s : Template) : (is : List Nat) → Option (Seen fun e => is.mapM (liveAt (slots e s)))
  | [] => some ⟨[],fun _ => rfl⟩
  | i::is => do
    let ⟨v,h⟩ ← live s i
    let ⟨vs,g⟩ ← fields s is
    return ⟨v::vs,fun e => by simp only [List.mapM_cons,h e,g e]; rfl⟩

structure Effect (cut : Nat) (cfg : RunPolicy) (s : Template) (m : Memory) (op : Op) where
  ok : Bool
  after : Template
  memory : Memory
  exact_ : ∀ e, Above cut e → runOp cfg (slots e s) m op = .ok ⟨ok,slots e after,memory⟩

end Vive.Core.Native.ObjectC.Managed.Symbolic
