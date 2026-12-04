-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Actors

/-! The protocol’s global phases. The first increment enables the compare-and-exchange. The winning exchange enables a signal, then the next token read selects failure cleanup. Between these operations the opposite actor may retry its own query. The counter has three references only while the worker holds its additional clone. -/
namespace Vive.C.Sync.Joined

open Scheduled (Note)
open Atomic (Heap put)

inductive Phase where
  | entry | cloned | ready | matched | cancelled | observed | cleaned | done
  deriving DecidableEq, Repr

def Phase.agents : Phase → Actors
  | .entry => (.compare,.clone)
  | .cloned => (.compare,.increase)
  | .ready => (.compare,.poll)
  | .matched => (.signal,.poll)
  | .cancelled => (.done,.poll)
  | .observed => (.done,.cleanup)
  | .cleaned => (.done,.release)
  | .done => (.done,.done)

def Phase.refs : Phase → UInt64 | .entry | .done => 2 | _ => 3
def Phase.flag : Phase → UInt64 | .entry | .cloned | .ready | .matched => 0 | _ => 1

def Config.final_ (c : Config) := c.goal+c.cleanup
def Config.active (c : Config) (seed : UInt64) := seed ≠ c.start ∧ seed+c.before_ = c.start
instance : Decidable (Config.active c seed) := by unfold Config.active; infer_instance

def Phase.value (c : Config) (seed : UInt64) : Phase → UInt64
  | .entry | .cloned => seed
  | .ready => c.start
  | .matched | .cancelled | .observed => c.goal
  | .cleaned | .done => c.final_

def Pair.shape (p : Pair) (base : Heap) (x b : UInt64) (n v : UInt64) :=
  put (put base p.token (some ⟨x,b⟩)) p.count (some ⟨n,v⟩)

def Pair.scene (p : Pair) (base : Heap) (seed : UInt64) (at_ : Phase) :=
  p.shape base 2 at_.flag at_.refs (at_.value p.c seed)

def predict (p : Pair) (seed : UInt64) (at_ : Phase) (side : Side) : Option (Note × Phase) :=
  let cmp := compared p.count p.c.start p.c.goal
  match at_,side with
  | .entry,.left | .cloned,.left => some (cmp seed,at_)
  | .entry,.right => some (cloned p.count,.cloned)
  | .cloned,.right => some (added p.count p.c.before_ seed,.ready)
  | .ready,.left => some (cmp p.c.start,.matched)
  | .ready,.right | .matched,.right => some (loaded p.token 0,at_)
  | .matched,.left => some (sent p.token,.cancelled)
  | .cancelled,.right => some (loaded p.token 1,.observed)
  | .observed,.right => some (added p.count p.c.cleanup p.c.goal,.cleaned)
  | .cleaned,.right => some (dropped p.count,.done)
  | _,_ => none

inductive Journal (p : Pair) (seed : UInt64) : Phase → List Note → Prop where
  | done : Journal p seed .done []
  | step (side : Side) (choice : predict p seed at_ side = some (note,next_))
      (tail : Journal p seed next_ xs) : Journal p seed at_ (note::xs)

theorem request (p : Pair) (seed : UInt64) (stage : Phase) (side : Side) :
    p.next stage.agents side = (predict p seed stage side).map (fun t => t.1.call) := by
  cases stage <;> cases side <;> rfl

theorem progress {p : Pair} {a : Phase} (plan : p.c.active seed) (choice : predict p seed a side = some (note,b)) :
    p.progress side note.reply a.agents = b.agents := by
  cases a <;> cases side <;> cases choice <;> try rfl
  all_goals simp [Pair.progress,Phase.agents,Pair.advance,compared,val,plan.1]

end Vive.C.Sync.Joined
