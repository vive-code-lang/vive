-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Parser
import Vive.C.Sync.Native.Executions
import Vive.C.Sync.Joined.Public
import Vive.C.Scalar.Header.Tokens

/-! Read the public mask, invocation, publication, restore and status sequence from an emitted translation unit. On an ordinary return the caller observes the worker status and its staged successful result. A failed mask acquisition returns before the worker starts. Restoration observes the heap and the result after the publication step. -/
namespace Vive.C.Sync.Native

open Atomic (Heap)
open Callback.Workers (Return)
open Scheduled (Note)
open Joined (Side)
open Scalar.Header (consume complete)
variable {h : Heap}

def masked (arity : Nat) (entry text : String) : Option String := do
  let ts ← Scalar.Lexer.functionTokens text
  let names := (List.range arity).map fun i => "x" ++ toString i
  let out := "x" ++ toString arity
  let formals := String.intercalate ", " (names.map ("uint64_t " ++ ·) ++ ["uint64_t *result"])
  let ts ← consume ("bool " ++ entry ++ "(" ++ formals ++ ") { uint64_t " ++ out ++ "; int prior;") ts
  let ts ← consume "if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior)) return false;" ts
  let .name worker::rest ← consume "bool ok = !(!" ts | none
  let args := String.intercalate ", " (names ++ ["&" ++ out])
  let rest ← consume ("(" ++ args ++ ")); if (ok) { *result = " ++ out ++ "; }") rest
  complete "if (pthread_setcancelstate(prior, NULL)) abort(); return ok; }" rest
  return worker

def header := masked 0

def target (u : TranslationUnit) (entry : String) := u.definitions.findSome? (header entry)

structure Receipt where
  status : Bool
  slot : Option UInt64
  deriving Repr, DecidableEq

def published (previous v : Option UInt64) : Receipt := ⟨v.isSome,v.orElse fun _ => previous⟩

def publish (previous : Option UInt64) (r : Return UInt64 Descriptor) : Option Receipt :=
  match r.status,r.slots with
  | .failure,_ => some ⟨false,previous⟩
  | .success,[.word w] => some ⟨true,some w⟩
  | _,_ => none

def deliver (previous : Option UInt64) (r : Run (Return UInt64 Descriptor)) : Option (Run Receipt) := do
  return ⟨←publish previous r.state,r.history,r.heap⟩

theorem delivery : deliver old (answer v xs h) = some ⟨published old v,xs,h⟩ := by cases v <;> rfl

/-- The final state at restoration. POSIX cancellation or an abort at that point
    receives the same state as ordinary restoration. -/
def invocation (u : TranslationUnit) (entry : String) (n : Nat) (text : String) (old : Option UInt64)
    (masked : Bool) (d : Decision h) (ss : List Side) : Option (Run Receipt) := do
  let sym ← target u entry
  if masked then deliver old (← execute (program u) n text sym d ss)
  else return ⟨⟨false,old⟩,[],h⟩

structure Binding (p : Core.Checked) (q : Core.CheckedProc) (u : TranslationUnit) (entry sym : String) where
  source : Joined.Certificate p q
  worker : Plan (program u) sym source.config source.seed
  found : target u entry = some sym

def connect (p : Core.Checked) (q : Core.CheckedProc) (u : TranslationUnit) (entry sym : String) :
    Core.Result (Binding p q u entry sym) := do
  let some source := Joined.certify? p q | throw "expected a source cancellation and cleanup handshake"
  let plan ← certify (program u) sym source.config source.seed
  if found : target u entry = some sym then return ⟨source,plan,found⟩
  throw "expected a masked public caller with one staged successful result"

variable {p : Core.Checked} {q : Core.CheckedProc} (b : Binding p q u entry sym) (lib : Atomic.Checked text)
  (budget : bound (program u) ≤ n)
include b

theorem Binding.unmasked {d : Decision h} : invocation u entry n text old false d ss = some ⟨⟨false,old⟩,[],h⟩ := by
  simp [invocation,b.found]

theorem Binding.publishes {d : Decision h} (ok : execute (program u) n text sym d ss = some (answer v xs h)) :
    invocation u entry n text old true d ss = some ⟨published old v,xs,h⟩ := by
  simp [invocation,b.found,ok,delivery]

include lib budget

theorem Binding.realizes (r : Joined.Result b.source.config b.source.seed xs v) (hist : Scheduled.History text h xs k)
    (old : Option UInt64) :
    ∃ (d : Decision h) (ss : List Side), invocation u entry n text old true d ss = some ⟨published old v,xs,h⟩ := by
  obtain ⟨d,ss,ok⟩ := b.worker.realizes lib budget b.source.enabled r hist
  exact ⟨d,ss,b.publishes ok⟩

theorem Binding.returns {d : Decision h} (ok : invocation u entry n text old true d ss = some out) :
    ∃ v, Joined.Result b.source.config b.source.seed out.history v ∧ out = ⟨published old v,out.history,h⟩ := by
  simp [invocation,b.found] at ok
  obtain ⟨end_,ran,sent⟩ := Option.bind_eq_some.mp ok
  obtain ⟨v,j,eq⟩ := b.worker.returns lib budget b.source.enabled ran
  rw [eq,delivery] at sent
  cases Option.some.inj sent
  exact ⟨v,j,rfl⟩

theorem Binding.fair (d : Decision h) (ticks : Nat → Side) (fair : Joined.Fair ticks) (now : Nat) :
    ∃ k xs v, Joined.Result b.source.config b.source.seed xs v ∧
      invocation u entry n text old true d (Joined.selection ticks now k) = some ⟨published old v,xs,h⟩ := by
  obtain ⟨k,out,ok⟩ := b.worker.terminates lib budget b.source.enabled d ticks fair now
  obtain ⟨v,j,eq⟩ := b.worker.returns lib budget b.source.enabled ok
  rw [eq] at ok
  exact ⟨k,out.history,v,j,b.publishes ok⟩

theorem Binding.launched (x : Keys) (free : Fresh h x) :
    invocation u entry n text old true (.accepted x free true) ss =
      if Joined.after_ .entry ss = .done then
        some ⟨published old (some b.source.config.final_),collected x b.source.config b.source.seed ss,h⟩
      else none := by
  simp [invocation,execute,b.found,Decision.choices,Decision.launch,b.worker.launched lib budget free b.source.enabled]
  split <;> simp [delivery]

end Vive.C.Sync.Native
