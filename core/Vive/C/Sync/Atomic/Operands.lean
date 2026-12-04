-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Registry
import Vive.Core.Reference.Library.Transfer.Exchange

/-! The ABI of the provider requests. Identity, operands and the optional result have fixed positions. The allocator supplies a fresh handle or failure on creation. Other calls preserve every input and write only the returned word stage, if any. -/
namespace Vive.C.Sync.Atomic

open Core.Reference (Value Slots Effect)
open Core.Reference.Library (word)

namespace Request

def raw (r : Option UInt64) : Request → Slots
  | .create x _ => #[word x,r.map Value.word]
  | .clone k | .release k => #[word k]
  | .load k => #[word k,r.map Value.word]
  | .store k x => #[word k,word x]
  | .modify k _ x => #[word k,word x,r.map Value.word]
  | .compare k x y => #[word k,word x,word y,r.map Value.word]

def args (q : Request) := q.raw none
def allocation (key : Option Key) : Request → Prop
  | .create _ k => k = key
  | _ => True

def response (q : Request) (ans : Reply) (m : Core.Reference.Memory) : Effect :=
  ⟨ans.ok,q.raw ans.output,m⟩

end Request

def operands (op : Op) (args : Slots) (key : Option Key) : Option Request :=
  match op,args.toList with
  | .create,[some (.word v),none] => some (.create v key)
  | .clone,[some (.word k)] => some (.clone k)
  | .release,[some (.word k)] => some (.release k)
  | .load,[some (.word k),none] => some (.load k)
  | .store,[some (.word k),some (.word x)] => some (.store k x)
  | .modify f,[some (.word k),some (.word x),none] => some (.modify k f x)
  | .compare,[some (.word k),some (.word x),some (.word y),none] => some (.compare k x y)
  | _,_ => none

def decode (symbol : String) (args : Slots) (key : Option Key) := (named symbol).bind fun op => operands op args key

theorem Request.operands (q : Request) (given : q.allocation k) : Atomic.operands q.op q.args k = some q := by
  cases q <;> try rfl
  cases given; rfl

theorem Request.decoded (q : Request) (given : q.allocation k) : decode q.op.symbol q.args k = some q := by
  rw [decode,named_symbol]
  exact q.operands given

structure State where
  heap : Heap := fun _ => none
  log : List Event := []

abbrev Allocator := State → Option Key
def State.next (s : State) (out : Outcome) : State := ⟨out.heap,s.log ++ out.events⟩
def State.project (s : State) := registry s.heap

def perform (text : String) (alloc : Allocator) (name : String) (args : Slots) (m : Core.Reference.Memory) (h : State) :
    Core.Result (Effect × State) := do
  let some q := decode name args (alloc h) | throw "invalid atomic operand shape"
  let some result_ := run text h.heap q | throw "undefined native atomic operation"
  return (q.response result_.reply m,h.next result_)

def driver (text : String) (alloc : Allocator) : Core.Reference.Provider.Driver State :=
  fun d args m host => match d.nativeLeaf with
    | some (.external name) => perform text alloc name args m host
    | _ => .error "expected external atomic provider"

theorem coherent : (driver text alloc).coherent := by
  intro l r leaf a b
  funext args m s
  unfold driver
  rw [a,b]

variable {q : Request} {alloc : Allocator} {h : State}

theorem performed (give : q.allocation (alloc h))
    (ran : run text h.heap q = some ret) :
    perform text alloc q.op.symbol q.args mem h = .ok (q.response ret.reply mem,h.next ret) := by
  simp [perform,q.decoded give,ran,pure,Except.pure]

theorem supplied {d : Core.Proc} (site : d.nativeLeaf = some (.external q.op.symbol)) (give : q.allocation (alloc h))
    (ran : run text h.heap q = some ret) :
    Core.Reference.Library.Transfer.Replied (driver text alloc).oracle q.op.symbol q.args mem h (q.response ret.reply mem) (h.next ret) := by
  have provided := performed (mem := mem) give ran
  intro out k
  constructor
  · rintro ⟨leaf,ext,answer⟩
    simp only [driver,ext,provided,Except.ok.injEq,Prod.mk.injEq] at answer
    exact ⟨answer.1.symm,answer.2.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨d,site,by simp only [driver,site,provided]⟩

end Vive.C.Sync.Atomic
