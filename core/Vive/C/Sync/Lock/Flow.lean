-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Simulation

/-! A complete shared-cell client has two fallible allocations, an edit whose status selects a bias, an optional second edit, and release followed by root recovery. The first edit remains effective even when its callback refuses. Blocking-lock errors and positive close observations can each be retried. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Term Env Mode Slots Return Test)
structure Config where
  initial : UInt64
  limit : UInt64
  accepted : UInt64
  refused : UInt64
  deriving DecidableEq, Repr

def Config.compare (c : Config) (n : UInt64) := decide (n < c.limit)
def Config.bias (c : Config) (b : Bool) := if b then c.accepted else c.refused
def Config.edited (c : Config) (n : UInt64) := c.initial+n
def Config.final_ (c : Config) (n : UInt64) (second : Bool) :=
  if second then c.edited n + c.bias (c.compare n) else c.edited n

def delta : Config := ⟨11,10,0,10⟩

structure Keys where
  data : UInt64
  lock : UInt64
  deriving DecidableEq, Repr

def env (n : UInt64) (ids : Keys) : Env := Callback.Workers.point ⟨none,0⟩ [n,ids.data,ids.lock]
def param : Term := .cell 0
def test (c : Config) (ok : Bool) := some (Test.mk .lt param (.word c.limit) ok)

theorem valid (n : UInt64) (ids : Keys) (c : Config) : Callback.Workers.Valid (env n ids) (test c (c.compare n)) := by
  intro g eq
  cases eq
  rfl

structure Values (W : Type) where
  zero : W
  one : W
  ptr : W
  id : W
  initial : W
  edited : W
  changed : W
  deriving DecidableEq, Repr

def symbol (c : Config) (tag : Bool) : Values Term :=
  let edited := Term.plus (.word c.initial) param
  ⟨.word 0,.word 1,.cell 1,.cell 2,.word c.initial,edited,.plus edited (.word (c.bias tag))⟩

def values (c : Config) (n : UInt64) (ids : Keys) : Values UInt64 :=
  ⟨0,1,ids.data,ids.lock,c.initial,c.edited n,c.final_ n true⟩

inductive PathKind
  | exhausted | refused | worked (locks : Nat) (second : Bool) (closes : Nat)
  deriving DecidableEq, Repr

namespace Values
variable (v : Values W)
def empty := Buffer.mk v.ptr v.zero v.one
def full := Buffer.mk v.ptr v.one v.one
def cleared := Buffer.mk v.zero v.zero v.zero
def result (second : Bool) := if second then v.changed else v.edited

def allocation : List (Event W) := [⟨.init,.buffer v.empty⟩,⟨.put v.empty v.initial,.buffer v.full⟩]
def release (n : W) : List (Event W) := [⟨.take v.full,.item v.empty n⟩,⟨.free v.empty,.buffer v.cleared⟩]
def creation := v.allocation ++ [Event.mk (.create v.full) (.id v.id)]
def refused := v.allocation ++ [Event.mk (.create v.full) .refused] ++ v.release v.initial
def update (wait before after_ : W) : List (Event W) :=
  [⟨.lock v.id wait,.buffer v.full⟩,⟨.take v.full,.item v.empty before⟩,
   ⟨.put v.empty after_,.buffer v.full⟩,⟨.unlock v.id v.full,.ack⟩]
def busy (wait : W) : Event W := Event.mk (.lock v.id wait) .refused
def stale : Event W := Event.mk (.close v.id) .refused
def try_ (second : Bool) := if second then v.update v.zero v.edited v.changed else [v.busy v.zero]
def edits (second : Bool) := v.update v.one v.initial v.edited ++ v.try_ second ++ [⟨.release v.id,.ack⟩]
def retirement (second : Bool) := Event.mk (.close v.id) (.buffer v.full) :: v.release (v.result second)
def events : PathKind → List (Event W)
  | .exhausted => [⟨.init,.refused⟩]
  | .refused => v.refused
  | .worked m b k => v.creation ++ List.replicate m (v.busy v.one) ++ v.edits b ++ List.replicate k v.stale ++ v.retirement b

def answer : PathKind → Option W | .worked _ b _ => some (v.result b) | _ => none
end Values

def modes : List Mode := [word,result]
def args (x : W) : Slots W V := [.word x,.vacant]
def returned (x : W) (v : Option W) : Return W V := ⟨.ofBool v.isSome,[.word x,Workers.stage v]⟩

abbrev specification (c : Config) (ok : Bool) (k : PathKind) := (symbol c ok).events k
abbrev expected (c : Config) (ok : Bool) (k : PathKind) : Return Term Nat := returned param ((symbol c ok).answer k)

theorem computation (c : Config) (n : UInt64) (ids : Keys) (k : PathKind) :
    (env n ids).map.result (expected c (c.compare n) k) = returned n ((values c n ids).answer k) := by
  cases k <;> first | rfl | (rename_i _ b _; cases b <;> rfl)

theorem journal (c : Config) (n : UInt64) (ids : Keys) (k : PathKind) :
    log (env n ids) (specification c (c.compare n) k) = (values c n ids).events k := by
  cases k <;> try rfl
  rename_i _ b _
  simp only [log,specification,Values.events,List.map_append,List.map_replicate]
  cases b <;> rfl

end Vive.C.Sync.Lock
