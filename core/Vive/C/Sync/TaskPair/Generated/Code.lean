-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Parser
import Vive.C.Sync.TaskPair.Physical
import Vive.C.Sync.Native.Worker

/-! Execution of the parsed task caller starts with a supplied input word and a vacant private result. It uses the same pthread and atomic service machine as the cancellation handshake. For a nonzero job, the symbolic launch follows a single known comparison on the input. -/
namespace Vive.C.Sync.TaskPair.Generated

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Callback.Workers (Program Mode Return concrete)
open Native (TestHead LiveHead TestPair LivePair Branch Cursor Run Descriptor Holds)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap}
open Callback.Workers (Algebra Cell Slots Preserves)

def params : List Mode := [⟨.word,false⟩,⟨.word,true⟩]

def open_ (p : Program) (a : Algebra W V) (n : Nat) (sym : String) (arg : W) :=
  (Native.boot p sym params [.word arg,.vacant]).bind (Native.seek p a n)

def first_ (p : Program) (n : Nat) (text sym : String) (arg : UInt64) (key : Option UInt64) (h : Heap) :=
  (open_ p concrete n sym arg).bind (Native.drain p n text [key] · h n)

def run (p : Program) (n : Nat) (text sym : String) (arg : UInt64) (key : Option UInt64)
    (started : Bool) (order : List Side) (h : Heap) :=
  (first_ p n text sym arg key h).bind (Native.go p n text · started order)

def ending (n : W) (v : Option W) : Return W V := ⟨.ofBool v.isSome,[.word n,v.elim .vacant .word]⟩
def answer (n : UInt64) (v : Option UInt64) (log : List Scheduled.Note) (h : Heap) : Run (Return UInt64 Descriptor) :=
  ⟨ending n v,log,h⟩

def branch (zero : Bool) : Algebra Term Nat :=
  {Native.symbols with test := fun p a b =>
    if p = .eq ∧ a = param zero ∧ b = .word 0 then some zero else Native.symbols.test p a b}

private theorem preserves (x : Keys) : Preserves x.env.map (branch (zero x.count)) concrete := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro pred a b value ok
  unfold branch at ok
  dsimp only at ok
  split at ok
  · rename_i eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    cases ok
    change some (x.env.eval (param (zero x.count)) == 0) = some (zero x.count)
    rw [param_eq]; rfl
  · exact (Native.preserves x.env).cmp _ _ _ _ ok

theorem began (entry : open_ p Native.symbols (Native.cost p) sym (param (zero x.count)) = some a) (bound : Holds p n) :
    open_ p concrete n sym x.count = some (Native.Bind.head x.env.map a) := by
  obtain ⟨state,first_,rest⟩ := Option.bind_eq_some.mp entry
  have init := Native.Bind.boot (args := [.word (param (zero x.count)),.vacant]) (sym := sym) (p := p) (ms := params) x.env.map
  rw [first_] at init
  change Native.boot p sym params [.word (x.env.eval (param (zero x.count))),.vacant] = some (Native.Bind.cursor x.env.map state) at init
  rw [param_eq] at init
  rw [open_,init]
  exact Native.Bind.seek (Native.preserves x.env) rest bound

theorem entered (begin_ : Native.startPair p (branch (zero x.count)) (Native.cost p) b = some team) (ok : Holds p n) :
    Native.startPair p concrete n (Native.Bind.branch x.env.map b) = some (team.map x) := by
  obtain ⟨l,left_,r⟩ := Option.bind_eq_some.mp begin_
  obtain ⟨q,right_,done_⟩ := Option.bind_eq_some.mp r
  cases done_
  simp [Native.startPair,Native.Bind.branch,Native.Bind.seek (preserves x) left_ ok,Native.Bind.seek (preserves x) right_ ok,Native.Pair.map]

theorem output (arg : Term) (v : Option Term) :
    Native.Bind.head x.env.map (.ret (ending arg v)) = .ret (ending (x.env.eval arg) (v.map x.env.eval)) := by cases v <;> rfl

end Vive.C.Sync.TaskPair.Generated
