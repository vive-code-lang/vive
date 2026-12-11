-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Parser

/-! The provider copies vv_buffer by value, so its interpretation is polymorphic in the descriptor. The caller supplies allocator and mutex-init outcomes, an actor identity and any reported lock error. A contending blocking lock suspends and a contending try-lock refuses. Unlock requires the current holder. The modeled descriptor remains physically stored while held. -/
namespace Vive.C.Sync.Shared

abbrev Key := UInt64
abbrev Thread := Nat

structure External where
  key : Option Key
  initialized : Bool
  actor : Thread
  denied : Bool
  observed : Option UInt64 := none

structure Cell (α : Type) where
  count : UInt64
  owner : Option Thread
  payload : α
  deriving Repr, DecidableEq

abbrev Heap α := Key → Option (Cell α)
def put (h : Heap α) (k : Key) (val : Option (Cell α)) : Heap α := fun i => if i = k then val else h i

inductive Request (α : Type) where
  | create (val : α) (alloc : Option Key) (init : Bool)
  | retain (key : Key)
  | release (key : Key)
  | close (key : Key) (observed : Option UInt64)
  | lock (key : Key) (tid : Thread) (wait : UInt64) (denied : Bool)
  | unlock (key : Key) (tid : Thread) (val : α)
  deriving Repr, DecidableEq

def Request.op : Request α → Op
  | .create .. => .create
  | .retain _ => .retain
  | .release _ => .release
  | .close .. => .close
  | .lock .. => .lock
  | .unlock .. => .unlock

def Request.key? : Request α → Option Key
  | .create _ k _ => k
  | .retain k | .release k | .close k _ | .lock k .. | .unlock k .. => some k

inductive Event (α : Type)
  | malloc (key : Option Key)
  | init (key : Key) (ok : Bool)
  | start (key : Key) (refs : UInt64)
  | count (key : Key) (order : Order) (old : UInt64) (next : Option UInt64)
  | put (key : Key) (val : α)
  | get (key : Key) (val : α)
  | lock (key : Key) (tid : Thread) (blocking : Bool) (ok : Option Bool)
  | unlock (key : Key) (tid : Thread)
  | destroy (key : Key)
  | free (key : Key)
  deriving Repr, DecidableEq

inductive Reply (α : Type)
  | waiting
  | refused
  | id (key : Key)
  | value (val : α)
  | ack
  deriving Repr, DecidableEq

def Reply.ok : Reply α → Option Bool
  | .waiting => none | .refused => some false | _ => some true

structure Outcome (α : Type) where
  heap : Heap α
  reply : Reply α
  events : List (Event α)

def created (h : Heap α) (v : α) (refs : UInt64) : Option Key → Bool → Outcome α
  | none,_ => ⟨h,.refused,[.malloc none]⟩
  | some k,false => ⟨h,.refused,[.malloc (some k),.init k false,.free k]⟩
  | some k,true => ⟨put h k (some ⟨refs,none,v⟩),.id k,[.malloc (some k),.init k true,.start k refs,.put k v]⟩

def updated (h : Heap α) (k : Key) (c : Cell α) (n : UInt64) (o : Order) : Outcome α :=
  ⟨put h k (some {c with count := n}),.ack,[.count k o c.count (some n)]⟩

def closed (h : Heap α) (k : Key) (c : Cell α) (read_ : UInt64) (order : Order) : Outcome α :=
  let e := Event.count k order read_ none
  if read_ = 0 then ⟨put h k none,.value c.payload,[e,.get k c.payload,.destroy k,.free k]⟩
  else ⟨h,.refused,[e]⟩

def acquired (h : Heap α) (k : Key) (c : Cell α) (tid : Thread) (block denied : Bool) : Outcome α :=
  let e := Event.lock k tid block
  if denied then ⟨h,.refused,[e (some false)]⟩
  else if c.owner = none then
    ⟨put h k (some {c with owner := some tid}),.value c.payload,[e (some true),.get k c.payload]⟩
  else if block then ⟨h,.waiting,[e none]⟩
  else ⟨h,.refused,[e (some false)]⟩

def released (h : Heap α) (k : Key) (c : Cell α) (tid : Thread) (v : α) : Outcome α :=
  ⟨put h k (some {c with owner := none,payload := v}),.ack,[.put k v,.unlock k tid]⟩

def Code.eval (h : Heap α) : Code → Request α → Option (Outcome α)
  | .create refs,.create v alloc init => some (created h v refs alloc init)
  | .retain n o,.retain k => (h k).map fun c => updated h k c (c.count+n) o
  | .release n o,.release k => (h k).map fun c => updated h k c (c.count-n) o
  | .close order,.close k read_ => (h k).map fun c => closed h k c (read_.getD c.count) order
  | .lock yes no,.lock k tid wait denied => (h k).map fun c => acquired h k c tid (if wait = 0 then no else yes) denied
  | .unlock,.unlock k tid val => do
    let c ← h k
    if c.owner = some tid then some (released h k c tid val) else none
  | _,_ => none

def run (text : String) (h : Heap α) (q : Request α) := (parse text q.op).bind (Code.eval h · q)
theorem Checked.run (s : Checked text) (h : Heap α) (q : Request α) : Shared.run text h q = Code.eval h q.op.expected q := by
  simp [Shared.run,s.read]

end Vive.C.Sync.Shared
