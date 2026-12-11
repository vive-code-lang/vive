-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Profile
import Vive.C.Sync.Scheduled.History

/-! The source/public frames of a scheduled atomic operation. Binding the one raw answer to the script determines its status and every retained, consumed and written slot. For a cancellation check the branch compares the returned word with zero. -/
namespace Vive.C.Sync.Scheduled

open Core.Reference (Slots)
open Core.Reference.Library
open Dialogue (Cells wordAt Replies Script Env Runs)
open Workers (Role)
open Cancellation (packed token)

def Initialized (r : Role) (v : Atomic.Reply) :=
  v.output.isSome = Atomic.Public.writes r.primitive v.ok ∧ v.ok = Atomic.Public.result r.primitive v.ok

def entry (r : Role) (x y z : UInt64) (v : Atomic.Reply) : Note := ⟨r.request x y z v.output,v⟩

def context (x y z : UInt64) (policy : Core.RunPolicy) := Env.initial #[word x,word y,word z] {} policy

def args (r : Role) (x y z : UInt64) : Slots :=
  match r with
  | .token op => op.arguments x
  | .atomic _ => Atomic.Public.args (r.request x y z none)

def result (r : Role) (x y z : UInt64) (v : Atomic.Reply) : Slots :=
  match r with
  | .atomic _ => Atomic.Public.final_ v (r.request x y z none)
  | .token .create => #[v.output.bind packed]
  | .token .clone => #[packed x,packed x]
  | .token .requested => #[packed x,v.output.map Core.Reference.Value.word]
  | .token .request | .token .check => #[packed x]
  | .token .release => #[none]

def raw : Role → Cells
  | .token .create => #[.word (.lit 0),.vacant]
  | .token .request => #[wordAt 0 0,.word (.lit 1)]
  | r => params r.primitive 0 (wordAt 0 0) .vacant

def next : Role → Bool → Script
  | .token .create,true => .done true #[token 0 1]
  | .token .create,false => .done false #[.vacant]
  | .token .clone,_ => .done true #[token 1 0,token 1 0]
  | .token .request,_ => .done true #[token 1 0]
  | .token .requested,_ => .done true #[token 1 0,wordAt 0 1]
  | .token .check,_ => .branch ⟨.eq,.ref (0,1),.lit 0⟩ (.done true #[token 1 0]) (.done false #[token 1 0])
  | .token .release,_ => .done true #[.vacant]
  | .atomic op,b => .done (Atomic.Public.result op b) (values op b)

theorem layout (r : Role) : script r =
    .call (.external r.primitive.symbol) (raw r) r.primitive.profile (next r true) (next r false) := by
  cases r <;> rename_i op <;> cases op <;> rfl

theorem start (r : Role) : (context x y z p).slots (inputs r) = args r x y z := by
  cases r <;> rename_i op <;> cases op <;> rfl

theorem send (r : Role) : (context x y z p).slots (raw r) = (r.request x y z a).args := by
  cases r <;> rename_i op <;> cases op <;> rfl

theorem size (r : Role) : (result r x y z v).size = (inputs r).size := by
  cases r <;> rename_i op <;> cases op <;> rfl

theorem chosen (r : Role) (ok : Bool) : (if ok then next r true else next r false) = next r ok := by cases ok <;> rfl

def bound (r : Role) (x y z : UInt64) (a : Option UInt64) (v : Atomic.Reply) (policy : Core.RunPolicy) :=
  (context x y z policy).bind ((r.request x y z a).raw v.output) {}

def returned (r : Role) (x y z : UInt64) (v : Atomic.Reply) := Core.Reference.Machine.Stop.returned (Workers.choice r v) (result r x y z v)

theorem finish {r : Role} {v : Atomic.Reply}
    (wb : v.output.isSome = Atomic.Public.writes r.primitive v.ok) (flag : v.ok = Atomic.Public.result r.primitive v.ok)
    (tail : Runs p oracle (next r v.ok) (bound r x y z a v policy) h stop m k) :
    stop = returned r x y z v ∧ k = h := by
  cases r <;> rename_i op <;> cases op
  case token.check =>
    rcases v with ⟨ok,val⟩
    cases val <;> try contradiction
    rename_i w
    have done_ := Runs.branch.mp tail
    change Runs _ _ (if w == 0 then _ else _) _ _ _ _ _ at done_
    change stop = .returned (w == 0) _ ∧ _
    cases eq : (w == 0) <;> rw [eq] at done_ <;> exact ⟨(Runs.done.mp done_).1,(Runs.done.mp done_).2.2⟩
  all_goals
    rcases v with ⟨ok,val⟩
    cases ok <;> cases val <;> try contradiction
    all_goals exact ⟨(Runs.done.mp tail).1,(Runs.done.mp tail).2.2⟩

end Vive.C.Sync.Scheduled
