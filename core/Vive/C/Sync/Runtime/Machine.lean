-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Admissible
import Vive.C.Sync.Atomic.Client
import Vive.C.Sync.Shared.Admissible
import Vive.C.Sync.Shared.Provider
import Vive.Core.Reference.Interleaving.HostProfile

/-! A mixed host for the reached synchronization operations. The two heaps keep their own reference inventories and share one event log. A caller chooses allocation, mutex initialization, lock error and actor identity for each request. The domain is the set of defined handle operations. The executable interpreter evaluates the checked code without reparsing at every step. -/
namespace Vive.C.Sync.Runtime

open Core.Reference (Slots Memory Effect Value)
open Core.Reference.Interleaving.Hosted (Driver)
open Core.Reference.Library.TaskGroup (Store)

structure Installed (text : String) : Prop where
  atom : Atomic.Checked text
  shared : Shared.Checked text

instance : Decidable (Installed text) := decidable_of_iff' (Atomic.Checked text ∧ Shared.Checked text)
  ⟨fun h => ⟨h.atom,h.shared⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩

inductive Event
  | atomic (call : Atomic.Request) (reply : Atomic.Reply) (events : List Atomic.Event)
  | shared (call : Shared.Request Value) (reply : Shared.Reply Value) (events : List (Shared.Event Value))

structure State where
  words : Atomic.Heap
  heap : Shared.Heap Value
  live : Atomic.Live words
  valid : Shared.Live heap
  past : List Event

def State.empty : State := ⟨fun _ => none,fun _ => none,.empty,.empty,[]⟩

def load (ty : Core.Ty) (s : State) : Store := ⟨Shared.bank ty id s.heap,Shared.shares s.heap,Atomic.registry s.words⟩

def State.post (s : State) (call : Atomic.Request) (t : Atomic.Outcome) (live : Atomic.Live t.heap) : State :=
  {s with words := t.heap,live,past := .atomic call t.reply t.events :: s.past}

def State.update (s : State) (call : Shared.Request Value) (out : Shared.Outcome Value) (valid : Shared.Live out.heap) : State :=
  {s with heap := out.heap,valid,past := .shared call out.reply out.events :: s.past}

abbrev Choices := String → Slots → State → Shared.External
abbrev Response := Option Effect × State

def atomic (s : Atomic.Checked text) (h : State) (q : Atomic.Request) (m : Memory) : Core.Result Response :=
  if ok : Atomic.Ready h.words q then
    match ran : q.op.expected.eval h.words q with
    | none => .error "missing atomic object"
    | some out =>
      let valid := s.live h.live ok ((s.run _ _).trans ran)
      .ok (some (q.response out.reply m),h.post q out valid)
  else .error "undefined atomic operation"

def shared (s : Shared.Checked text) (h : State) (q : Shared.Request Value) (m : Memory) : Core.Result Response :=
  if ok : Shared.Ready h.heap q then
    match ran : q.op.expected.eval h.heap q with
    | none => .error "missing shared object"
    | some out =>
      let valid := (s.step h.valid ok ((s.run _ _).trans ran)).live h.valid
      .ok (q.effect m out.reply,h.update q out valid)
  else .error "undefined shared operation"

def perform (s : Installed text) (e : Shared.External) (sym : String) (input : Slots) (m : Memory) (h : State) :
    Core.Result Response :=
  if let some name := Shared.named sym then
    match Shared.decode e name input with
    | some call => shared s.shared h call m
    | none => .error "expected shared-cell operands"
  else
    match Atomic.decode sym input e.key with
    | some call => atomic s.atom h call m
    | none => .error "expected atomic operands"

def driver (s : Installed text) (e : Choices) : Driver State := fun decl args m h =>
  match decl.nativeLeaf with
  | some (.external sym) => perform s (e sym args h) sym args m h
  | _ => .error "expected synchronization provider"

def serial (s : Installed text) (e : Choices) : Core.Reference.Provider.Driver State := fun d args m h => do
  let (some value,k) ← driver s e d args m h | throw "blocked mutex"
  return (value,k)

theorem coherent : (serial s e).coherent := by
  intro d k leaf a b
  funext args m h
  simp only [serial,driver,a,b]

end Vive.C.Sync.Runtime
