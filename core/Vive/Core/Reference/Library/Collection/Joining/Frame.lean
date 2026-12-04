-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Queue
import Vive.Core.Reference.Library.Collection.Cloning.Builder

/-! Each settled slot stores the initialized destination and
    the next position within a row or separator. The pending
    slot has the same layout and lends a single source item. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining

def fields (m : Bool) (record : List α → α) (dest row index offset n gap : α) :=
  if m then record [record [row,index],record [offset],dest,n,gap] else record [dest,row,index,n]
def wire (m : Bool) (rows sep : α) (tail : List (Option α)) := some rows::(if m then [some sep] else [])++tail
abbrev val (n : Nat) := word n.toUInt64
abbrev scalar (n : Nat) := Value.word n.toUInt64
namespace Cursor
variable (c : Cursor)
def row := c.place.row
def index := if c.place.gap then 0 else c.pos
def offset (r : Request) := if c.place.gap then c.pos else if c.row=0 then 0 else r.sep.size
def gap := if c.place.gap then 1 else 0
def state (r : Request) (m : Bool) (dst : Value) (n : Nat) := fields m Value.record dst
  (scalar c.row) (scalar c.index) (scalar (c.offset r)) (scalar n) (scalar c.gap)
end Cursor
structure State (m : Bool) where
  src : Request
  cur : Cursor
  items : List Value
  valid : cur.valid src m
  length : items.length+cur.unread.length=src.total m
  bound : src.total m<2^64
namespace State
variable {m : Bool} (s : State m)
abbrev n := s.cur.unread.length
def vector := s.src.vector m s.items
def token := s.cur.state s.src m s.vector s.n
def initial (r : Request) (m : Bool) (ok : r.ok m) : State m :=
  ⟨r,Cursor.start r m,[],Cursor.start_valid,by simp [Request.total],r.fits m ok⟩
def tokenAt (r : Request) (m : Bool) := (Cursor.start r m).state r m (r.vector m []) (r.total m)
def spec (m : Bool) (r : Request) := r.call m (tokenAt r m)
theorem token_init (ok : r.ok m) : (initial r m ok).token=tokenAt r m := by
  simp [token,initial,tokenAt,n,vector,Request.total]
theorem fit : s.n<2^64 := by have := s.length;have := s.bound;unfold n;omega
def live := s.cur.unread≠[]
instance : Decidable s.live := by
  unfold live; cases s.cur.unread
  · exact isFalse (fun h=>h rfl)
  · exact isTrue (List.cons_ne_nil _ _)
def route (h : s.live) := s.cur.route s.valid h
def landed (h : s.live) : State m :=
  {s with cur:=s.cur.seek m,valid:=(s.cur.found (s.route h)).1,
          length:=by rw [(s.cur.found (s.route h)).2.2];exact s.length}
theorem target (h : s.live) : (s.landed h).cur.ready := (s.cur.found (s.route h)).2.1
theorem kept (h : s.live) : (s.landed h).cur.unread=s.cur.unread := (s.cur.found (s.route h)).2.2
def put (v : Value) (h : s.cur.ready) : State m :=
  ⟨s.src,s.cur.bump,s.items++[v],s.cur.advanced h s.valid,by
    have e := s.length
    rw [s.cur.split h] at e
    simp at *; omega,s.bound⟩
def args (xs : List (Option Value)) := (wire m s.src.rows.value (Store.slice s.src.sep) xs).toArray
def call (xs : List (Option Value)) (out : Option (List (Option Value))) (cost := 0) : Adapter.Call :=
  let mem := s.src.after m
  ⟨s.args xs,mem,s.src.rows.policy,cost,out.isSome,s.args (out.getD xs),mem⟩
def loaned (h : s.live) := (s.cur.unread.head h)
def next : Adapter.Call := s.call [s.token,none,none]
  (if h : s.live then some [none,some (s.landed h).token,some (.reference (s.loaned h))] else none) s.cur.blocks.length
def finish (early : Bool) := s.call [s.token,none] (if early || !decide s.live then some [none,some s.vector] else none)
def retry := s.call [s.token,none] (some [none,some s.token])
def store (x : Value) (ready : s.cur.ready) := s.call [s.token,x,none] (some [none,none,some (s.put x ready).token])
def apply (x : Value) := if h : s.live then (s.landed h).put x (s.target h) else s
def final (s : State m) : List Value → State m
  | [] => s
  | x::xs => (s.apply x).final xs
theorem move (h : s.live) (x) : (s.apply x).cur.unread=s.cur.unread.tail := by
  have l := (s.landed h).cur.split (s.target h)
  rw [s.kept] at l
  rw [apply,dif_pos h,l];rfl
theorem used (h : s.live) (x) : (s.apply x).items=s.items++[x] := by rw [apply,dif_pos h];rfl
theorem preserved (x) : (s.apply x).src=s.src := by unfold apply; split <;> rfl
theorem arrived (xs : List Value) (h : xs.length≤s.n) :
    (s.final xs).src=s.src ∧ (s.final xs).items=s.items++xs ∧ (s.final xs).cur.unread=s.cur.unread.drop xs.length := by
  induction xs generalizing s with
  | nil => simp [final]
  | cons x xs ih =>
    have live : s.live := by intro e; simp [n,e] at h
    have new := s.move live x
    have enough : xs.length≤(s.apply x).n := by simp [n,new] at *;omega
    obtain ⟨src,items,unread⟩ := ih _ enough
    rw [final,src,preserved,items,used s live,unread,new]
    cases s.cur.unread <;> simp [List.append_assoc]
end State
structure Visit (m : Bool) where
  slot : State m
  ready : slot.cur.ready
  item : Value
def Visit.spec (v : Visit m) := v.slot.store v.item v.ready
end Joining

end Vive.Core.Reference.Library.Collection
