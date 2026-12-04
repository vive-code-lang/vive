-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Flow

/-! A common trace records element transfers and the payload crossing each mutex boundary. The source represents the protected word as an owned singleton buffer value. The C observation uses its actual pointer, length and capacity, retaining the transferred word at the put and take operations. -/
namespace Vive.C.Sync.Lock.Typed

open Callback.Workers (Term)
inductive Local (W : Type)
  | init (ok : Bool)
  | put (value : W)
  | take (value : W)
  | free
  deriving Repr, DecidableEq

inductive Packet (W : Type)
  | create (item : W) (key : Option W)
  | lock (key wait : W) (reply : Option W)
  | unlock (key item : W)
  | release (key : W)
  | close (key : W) (item : Option W)
  deriving Repr, DecidableEq

inductive Message (W : Type)
  | local_ (op : Local W)
  | raw (packet : Packet W)
  deriving Repr, DecidableEq

def Local.map (f : W → T) : Local W → Local T
  | .init ok => .init ok
  | .put v => .put (f v)
  | .take v => .take (f v)
  | .free => .free

def Packet.map (f : W → T) : Packet W → Packet T
  | .create v k => .create (f v) (k.map f)
  | .lock k w v => .lock (f k) (f w) (v.map f)
  | .unlock k v => .unlock (f k) (f v)
  | .release k => .release (f k)
  | .close k v => .close (f k) (v.map f)

def Message.map (f : W → T) : Message W → Message T
  | .local_ op => .local_ (op.map f)
  | .raw pkt => .raw (pkt.map f)

def Message.physical (v : Values W) : Message W → Event W
  | .local_ (.init ok) => ⟨.init,if ok then .buffer v.empty else .refused⟩
  | .local_ (.put n) => ⟨.put v.empty n,.buffer v.full⟩
  | .local_ (.take n) => ⟨.take v.full,.item v.empty n⟩
  | .local_ .free => ⟨.free v.empty,.buffer v.cleared⟩
  | .raw (.create _ k) => ⟨.create v.full,k.elim .refused .id⟩
  | .raw (.lock k w item) => ⟨.lock k w,if item.isSome then .buffer v.full else .refused⟩
  | .raw (.unlock k _) => ⟨.unlock k v.full,.ack⟩
  | .raw (.release k) => ⟨.release k,.ack⟩
  | .raw (.close k item) => ⟨.close k,if item.isSome then .buffer v.full else .refused⟩

variable (v : Values W)
def init (ok : Bool) : Message W := .local_ (.init ok)
def create (key : Option W) : List (Message W) := [init true,.local_ (.put v.initial),.raw (.create v.initial key)]
def free (n : W) : List (Message W) := [.local_ (.take n),.local_ .free]
def update (wait before after_ : W) : List (Message W) :=
  [.raw (.lock v.id wait (some before)),.local_ (.take before),.local_ (.put after_),.raw (.unlock v.id after_)]
def busy (wait : W) := Message.raw (.lock v.id wait none)
def stale := Message.raw (.close v.id none)
def again (second : Bool) := if second then update v v.zero v.edited v.changed else [busy v v.zero]
def edits (second : Bool) := update v v.one v.initial v.edited ++ again v second ++ [.raw (.release v.id)]
def retire (second : Bool) : List (Message W) := .raw (.close v.id (some (v.result second))) :: free (v.result second)
def messages : PathKind → List (Message W)
  | .exhausted => [init false]
  | .refused => create v none ++ free v.initial
  | .worked m b k => create v (some v.id) ++ List.replicate m (busy v v.one) ++ edits v b ++ List.replicate k (stale v) ++ retire v b

theorem physical (k : PathKind) : (messages v k).map (Message.physical v) = v.events k := by
  cases k <;> try rfl
  rename_i _ b _
  simp only [messages,Values.events,List.map_append,List.map_replicate]
  cases b <;> rfl

theorem interpreted (c : Config) (n : UInt64) (keys : Keys) (k : PathKind) :
    (messages (symbol c (c.compare n)) k).map (Message.map (Lock.env n keys).eval) = messages (values c n keys) k := by
  cases k <;> try rfl
  rename_i _ b _
  simp only [messages,List.map_append,List.map_replicate]
  cases b <;> rfl

end Vive.C.Sync.Lock.Typed
