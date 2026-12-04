-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Parser

/-! Interpret the parsed atomic C operations at a sequential primitive order. A word identifies the allocation reached by the checked uintptr_t round trip. A fresh allocation is private through initialization. The trace distinguishes reads, writes, read-modify-write operations, initialization and deallocation. Counts and values use the target’s unsigned 64-bit arithmetic. -/
namespace Vive.C.Sync.Atomic

abbrev Key := UInt64

structure Cell where
  refs : UInt64
  value : UInt64
  deriving Repr, DecidableEq

abbrev Heap := Key → Option Cell

def put (heap : Heap) (key : Key) (val : Option Cell) : Heap := fun k => if k = key then val else heap k

inductive Request
  | create (initial : UInt64) (alloc : Option Key)
  | clone (key : Key)
  | release (key : Key)
  | load (key : Key)
  | store (key : Key) (val : UInt64)
  | modify (key : Key) (op : Update) (operand : UInt64)
  | compare (key : Key) (expected desired : UInt64)
  deriving Repr, DecidableEq

def Request.op : Request → Op
  | .create .. => .create
  | .clone .. => .clone
  | .release .. => .release
  | .load .. => .load
  | .store .. => .store
  | .modify _ f _ => .modify f
  | .compare .. => .compare

def Request.id? : Request → Option Key
  | .create _ key => key
  | .clone k | .release k | .load k | .store k _ | .modify k .. | .compare k .. => some k

inductive Field where | refs | value deriving Repr, DecidableEq

inductive Access
  | read (value : UInt64)
  | write (value : UInt64)
  | rmw (old value : UInt64)
  deriving Repr, DecidableEq

def Access.read? : Access → Option UInt64 | .read n | .rmw n _ => some n | _ => none
def Access.writes? : Access → Option UInt64 | .write n | .rmw _ n => some n | _ => none

inductive Event
  | alloc (key : Option Key)
  | init (key : Key) (field : Field) (val : UInt64)
  | access (key : Key) (field : Field) (mode : Order) (action : Access)
  | free (key : Key)
  deriving Repr, DecidableEq

structure Reply where
  ok : Bool
  output : Option UInt64
  deriving Repr, DecidableEq

structure Outcome where
  heap : Heap
  reply : Reply
  events : List Event

def created (h : Heap) (refs initial : UInt64) : Option Key → Outcome
  | none => ⟨h,⟨false,none⟩,[.alloc none]⟩
  | some k => ⟨put h k (some ⟨refs,initial⟩),⟨true,some k⟩,[.alloc (some k),.init k .refs refs,.init k .value initial]⟩

def increased (h : Heap) (k : Key) (c : Cell) (delta : UInt64) (o : Order) : Outcome :=
  let n := c.refs+delta
  ⟨put h k (some {c with refs := n}),⟨true,none⟩,[.access k .refs o (.rmw c.refs n)]⟩

def decreased (h : Heap) (k : Key) (c : Cell) (amount threshold : UInt64) (o : Order) : Outcome :=
  let n := c.refs-amount
  let freed := c.refs == threshold
  let after_ := put h k (if freed then none else some {c with refs := n})
  ⟨after_,⟨true,none⟩,.access k .refs o (.rmw c.refs n) :: if freed then [.free k] else []⟩

def post (h : Heap) (k : Key) (c : Cell) (o : Order) (act : Access) (out : Option UInt64) : Outcome :=
  let after_ := match act.writes? with
    | some n => put h k (some {c with value := n})
    | none => h
  ⟨after_,⟨true,out⟩,[.access k .value o act]⟩

/-- Strong CAS updates the expected-value object only on comparison
    failure. The C statement following the primitive publishes the
    current contents of that local object on either path. -/
def compare (h : Heap) (k : Key) (c : Cell) (expected desired : UInt64) (yes no : Order) : Outcome :=
  if c.value = expected then post h k c yes (.rmw c.value desired) (some expected)
  else post h k c no (.read c.value) (some c.value)

def Code.eval (h : Heap) : Code → Request → Option Outcome
  | .create refs,.create val key => some (created h refs val key)
  | .clone d o,.clone key => (h key).map fun c => increased h key c d o
  | .release d last o,.release key => (h key).map fun c => decreased h key c d last o
  | .load o,.load key => (h key).map fun c => post h key c o (.read c.value) (some c.value)
  | .store o,.store key n => (h key).map fun c => post h key c o (.write n) none
  | .modify f o,.modify key _ n => (h key).map fun c => post h key c o (.rmw c.value (f.apply c.value n)) (some c.value)
  | .compare yes no,.compare key x y => (h key).map fun c => Atomic.compare h key c x y yes no
  | _,_ => none

def run (text : String) (h : Heap) (q : Request) := (parse text q.op).bind (Code.eval h · q)

theorem Checked.run (s : Checked text) (h : Heap) (q : Request) : Atomic.run text h q = Code.eval h q.op.expected q := by
  simp [Atomic.run,s.read]

end Vive.C.Sync.Atomic
