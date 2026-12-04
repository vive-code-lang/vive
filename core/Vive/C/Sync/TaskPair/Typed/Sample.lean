-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Actors
import Vive.C.Sync.TaskPair.Graph

/-! Supply the job word to the checked instruction reader. Input zero and nonzero form two equivalence classes for the branch. The token and the job retain separate symbols, and the final sum retains its wrapping word interpretation. -/
namespace Vive.C.Sync.TaskPair.Typed

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Core.Reference Interleaving
open Core.Reference.Library.Adapter (Payload Symbol Number)
open Source (Input Obj Field Frame Demand Head Cursor field demand demands Ref Actors)
open Runtime (State Installed driver)
open Segments (Clock span)

structure Sample (z : Bool) where
  runtime : Input
  eq : zero runtime.keys.count = z

variable {p : Core.Checked} {z : Bool} {x : Sample z} {r : Ref p}

abbrev env (x : Sample z) := Source.env x.runtime

def term : Number Term → Term | .lit x => .word x | .ref t => t

theorem number (a : Number Term) : (env x).number a = x.runtime.keys.env.eval (term a) := by cases a <;> rfl

theorem argument (x : Sample z) : x.runtime.keys.env.eval (param z) = x.runtime.keys.count :=
  (congrArg (x.runtime.keys.env.eval ∘ param) x.eq.symm).trans (param_eq _)

theorem isZero (x : Sample z) : (x.runtime.keys.env.eval (param z) == 0) = z := by rw [argument]; exact x.eq

@[noinline] def sourceReader (z : Bool) (p : Core.Checked) : Core.Reference.Library.Adapter.Reader (env (z := z)) p where
  primitive := Core.Reference.Library.Adapter.structured? (fun (x : Sample z) => Source.input x.runtime)
  compare := fun op a b => match op with
    | .eq => if h : term a = param z ∧ term b = .word 0 then
        some ⟨z,fun x => by rw [number,number,h.1,h.2]; exact isZero x⟩
      else none
    | _ => none
  calculate := fun op a b => match op with
    | .add => some ⟨.ref (.plus (term a) (term b)),fun _ => by rw [number,number]; rfl⟩
    | _ => none

def parameters (z : Bool) : Frame := #[field (param z),.vacant]

def cursor (q : Ref p) (z : Bool) : Cursor p := .first q (parameters z)

abbrev advance (z : Bool) (h : Head p) (q : Recipe) := Segments.post (sourceReader z p) h (demand q)
def reader (z : Bool) (p : Core.Checked) : Reader (Head p) where
  terminal := Segments.Head.stopped
  send := fun h r => (advance z h r).map fun a => (a.next.head,a.next.length)
  live := by
    intro h r k eq
    obtain ⟨u,_,_⟩ := Option.map_eq_some'.mp eq
    rw [u.open_]; rfl

abbrev Fork (t : Cursor p) := Segments.Fork t

abbrev pathLeft (z : Bool) {t : Cursor p} (f : Fork t) := Segments.walk (sourceReader z p) f.first
abbrev pathRight (z : Bool) {t : Cursor p} (f : Fork t) := Segments.walk (sourceReader z p) f.second
def team (z : Bool) {t : Cursor p} (f : Fork t) := Joined.Network.Team.mk (pathLeft z f).head (pathRight z f).head

end Vive.C.Sync.TaskPair.Typed
