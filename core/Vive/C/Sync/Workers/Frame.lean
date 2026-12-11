-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Frame
import Vive.C.Sync.Cancel.History

/-! A private worker for a synchronization operation has one physical word for each source slot, nested in the declared resource structs where appropriate. The consumed handle’s bytes survive in private storage on release. Source observations consult the live slots at the returned exit. -/
namespace Vive.C.Sync.Workers

open Callback.Workers (Cell Slots Shape Mode Leaf Return)
open Core.Reference.Library.Cancellation (Operation)
open Atomic (Op)

inductive Role where
  | atomic (op : Op)
  | token (op : Operation)
  deriving DecidableEq, Repr

def Role.named (name : String) : Option Role :=
  (Atomic.all.find? (Atomic.Public.name · == name)).map .atomic <|> (Operation.named name).map .token

def Role.primitive : Role → Op
  | .atomic op => op
  | .token .create => .create
  | .token .clone => .clone
  | .token .request => .store
  | .token .requested | .token .check => .load
  | .token .release => .release

def Role.create (r : Role) := r.primitive == .create
def Role.tests (r : Role) := r == .token .check
def choice (r : Role) (rep : Atomic.Reply) := if r.tests then rep.output.getD 0 == 0 else rep.ok

def Role.request (r : Role) (x y z : UInt64) (alloc : Option UInt64) : Atomic.Request :=
  match r with
  | .token op => Cancel.request x alloc op
  | .atomic .create => .create x alloc
  | .atomic .clone => .clone x
  | .atomic .release => .release x
  | .atomic .load => .load x
  | .atomic .store => .store x y
  | .atomic (.modify f) => .modify x f y
  | .atomic .compare => .compare x y z

theorem Role.operation (r : Role) : (r.request x y z alloc).op = r.primitive := by cases r <;> rename_i op <;> cases op <;> rfl
theorem Role.allocation (r : Role) : (r.request x y z alloc).allocation alloc := by
  cases r <;> rename_i op <;> cases op <;> first | rfl | trivial

structure Names where
  atom : String
  cancel : String
  deriving Repr, DecidableEq

def scalar : Mode := ⟨.word,false⟩
def output : Mode := ⟨.word,true⟩
def atom (n : Names) : Mode := ⟨.record n.atom 1,true⟩
def token (n : Names) : Mode := ⟨.box n.cancel n.atom,true⟩

def raw (op : Op) (x y z stage : α) :=
  match op with
  | .create | .load => [x,stage]
  | .clone | .release => [x]
  | .store => [x,y]
  | .modify _ => [x,y,stage]
  | .compare => [x,y,z,stage]

def modes (op : Op) := raw op scalar scalar scalar output
def signature (r : Role) (n : Names) : List Mode :=
  match r with
  | .atomic .create => [scalar,atom n]
  | .atomic .clone => [atom n,atom n]
  | .atomic op => raw op (atom n) scalar scalar output
  | .token .clone => [token n,token n]
  | .token .requested => [token n,output]
  | .token _ => [token n]

def stage (v : Option W) : Cell W V := v.map .word |>.getD .vacant

def frame (r : Role) (x y z : W) (v : Option W) (copied : Bool) : Slots W V :=
  match r with
  | .atomic .clone | .token .clone => [.word x,if copied then .word x else .vacant]
  | .atomic op => raw op (.word x) (.word y) (.word z) (stage v)
  | .token .create => [stage v]
  | .token .requested => [.word x,stage v]
  | .token _ => [.word x]

def issue (r : Role) (lit : UInt64 → W) (x y z : W) (out : Option W) : Slots W V :=
  match r with
  | .token .create => [.word (lit 0),stage out]
  | .token .request => [.word x,.word (lit 1)]
  | _ => raw r.primitive (.word x) (.word y) (.word z) (stage out)

def response (r : Role) (lit : UInt64 → W) (x y z : W) (ok : Bool) (out : Option W) : Leaf W V :=
  ⟨r.primitive.symbol,issue r lit x y z none,⟨.ofBool ok,issue r lit x y z out⟩⟩

def result (r : Role) (x y z : W) (ok clear : Bool) (out : Option W) : Return W V :=
  ⟨.ofBool (if r.tests then clear else ok),frame r x y z out true⟩

def answer (r : Role) (lit : UInt64 → W) (x y z : W) (ok clear : Bool) (out : Option W) : Callback.Workers.Answer W V :=
  ⟨result r x y z ok clear out,[response r lit x y z ok out]⟩

abbrev Values := Slots UInt64 Views.Descriptor

end Vive.C.Sync.Workers
