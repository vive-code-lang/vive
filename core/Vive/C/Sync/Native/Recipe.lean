-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Symbolic
import Vive.C.Sync.Native.Frame
import Vive.C.Sync.Joined.Command
import Vive.C.Sync.Joined.Phases
import Vive.C.Sync.Workers.Host

/-! Symbolic requests in the joined handshake. Only the two allocation identities are parameters. Literal operands and observed values come from the source-derived configuration. Interpreting these names gives the exact typed C request, stages and expected primitive event. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Term Env Map Algebra Leaf)
open Joined (Command)
open Scheduled (Note)
abbrev Descriptor := Views.Descriptor

def first : Term := .cell 0
def second : Term := .cell 1

structure Keys where
  token : UInt64
  count : UInt64
  deriving DecidableEq, Repr

def Keys.env (x : Keys) := Callback.Workers.point ⟨none,0⟩ [x.token,x.count]
def Keys.state (x : Keys) : Joined.State := {token := x.token,count := x.count}
def Keys.pair (x : Keys) (c : Joined.Config) : Joined.Pair := ⟨c,x.token,x.count⟩

structure Recipe where
  cmd : Command
  ok : Bool
  output : Option Term
  deriving Repr, DecidableEq

def Recipe.arg (r : Recipe) := match r.cmd with
  | .newToken => Term.word 0
  | .newCounter n => .word n
  | .signal | .check | .cloneToken | .releaseToken => first
  | _ => second

def Recipe.mode (r : Recipe) := Workers.modes r.cmd.role.primitive
def Recipe.leaf (r : Recipe) : Leaf Term Nat :=
  Workers.response r.cmd.role Term.word r.arg (.word r.cmd.second) (.word r.cmd.third) r.ok r.output

def Recipe.reply (r : Recipe) (x : Keys) : Atomic.Reply := ⟨r.ok,r.output.map x.env.eval⟩
def Recipe.note (r : Recipe) (x : Keys) := r.cmd.note x.state (r.reply x)

theorem Recipe.key (r : Recipe) (x : Keys) : x.env.eval r.arg = r.cmd.first x.state := by
  rcases r with ⟨cmd,ok,out⟩
  cases cmd <;> rfl

private theorem mapped (e : Env) (role : Workers.Role) (x y z : Term) (v : Option Term) :
    e.map.slots (Workers.issue role Term.word x y z v) = Workers.issue role id (e.eval x) (e.eval y) (e.eval z) (v.map e.eval) := by
  cases role <;> rename_i op <;> cases op <;> cases v <;> rfl

theorem Recipe.inputs (r : Recipe) (x : Keys) : x.env.map.slots r.leaf.slots = Workers.pack (r.note x).call.args := by
  simp only [leaf,Workers.response,mapped,Env.eval,key,Option.map_none]
  exact (Workers.raw_return _).symm

theorem Recipe.outputs (r : Recipe) (x : Keys) :
    x.env.map.slots r.leaf.returned.slots = Workers.pack ((r.note x).call.raw (r.note x).reply.output) := by
  simp only [leaf,Workers.response,mapped,Env.eval,key]
  exact (Workers.raw_return _).symm

theorem Recipe.primitive (r : Recipe) : (r.note x).call.op = r.cmd.role.primitive := Workers.Role.operation _

namespace Recipe
def created (cmd : Command) (v : Option Term) : Recipe := ⟨cmd,v.isSome,v⟩
def ack (c : Command) : Recipe := ⟨c,true,none⟩
def value (c : Command) (n : UInt64) : Recipe := ⟨c,true,some (.word n)⟩

def forecast (c : Joined.Config) (seed : UInt64) (at_ : Joined.Phase) (side : Joined.Side) : Option (Recipe × Joined.Phase) :=
  let cmp := value (.compare c.start c.goal)
  match at_,side with
  | .entry,.left | .cloned,.left => some (cmp seed,at_)
  | .entry,.right => some (ack .clone,.cloned)
  | .cloned,.right => some (value (.increase c.before_) seed,.ready)
  | .ready,.left => some (cmp c.start,.matched)
  | .ready,.right | .matched,.right => some (value .check 0,at_)
  | .matched,.left => some (ack .signal,.cancelled)
  | .cancelled,.right => some (value .check 1,.observed)
  | .observed,.right => some (value (.increase c.cleanup) c.goal,.cleaned)
  | .cleaned,.right => some (ack .release,.done)
  | _,_ => none

theorem predicts (x : Keys) (stage : Joined.Phase) (side : Joined.Side) :
    (forecast c seed stage side).map (fun (r,s) => (r.note x,s)) = Joined.predict (x.pair c) seed stage side := by
  cases stage <;> cases side <;> rfl

def opening (seed : UInt64) := [created .newToken (some first),created (.newCounter seed) (some second),ack .cloneToken,ack .clone]
def closing := [ack .release,ack .release,ack .releaseToken,ack .releaseToken]
def denial := [created .newToken none]
def undo (seed : UInt64) := [created .newToken (some first),created (.newCounter seed) none,ack .releaseToken]
def after_ (c : Joined.Config) := value .load c.final_ :: closing
end Recipe

end Vive.C.Sync.Native
