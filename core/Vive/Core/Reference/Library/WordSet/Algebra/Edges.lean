-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetScan.Owning
import Vive.Core.Reference.Library.Adapter.Specialize

/-! The iterator keeps the active cursor and the other set. The
    right-only pass is the only state with the inputs reversed. -/
namespace Vive.Core.Reference.Library.WordSet.Algebra
open Adapter

inductive Mode where | union | intersection | difference | symmetric | right
  deriving DecidableEq
def Mode.code : Mode → UInt64
  | .union => 0 | .intersection => 1 | .difference => 2 | .symmetric => 3 | .right => 4
def Mode.pack (k : Mode) (active other : Value) := Value.record [active,other,.word k.code]

namespace Edge
structure Input where
  active : SetScan.Request
  other : Value
  mode : Mode
def Input.cursor (x : Input) := x.mode.pack (x.active.t.cursor x.active.start) x.other
def Input.call (x : Input) (args out : Slots) : Call :=
  ⟨args,x.active.mem,x.active.policy,0,true,out,x.active.mem⟩
def start (k : Mode) (x : Input) : Call :=
  x.call #[some x.active.t.owner,some x.other,none] #[none,none,some (k.pack (x.active.t.cursor 0) x.other)]
def close (x : Input) : Call :=
  let sets := if x.mode=.right then #[none,some x.other,some x.active.t.owner]
              else #[none,some x.active.t.owner,some x.other]
  x.call #[some x.cursor,none,none] sets
abbrev Held := {x : Input // x.active.hit.2.isSome}
def resume (v : Held) : Call :=
  let x := v.val
  let before := x.mode.pack x.active.visit.output x.other
  let after := x.mode.pack (x.active.t.cursor x.active.stop.toUInt64) x.other
  x.call #[some before,none] #[none,some after]

inductive Mark where | offset | next | mode deriving DecidableEq
inductive Data where | active | other | item deriving DecidableEq
private abbrev Part := Payload Mark Data
private abbrev Frame := Structured Mark Data
private def owner : Part := .atom .active
private def other : Part := .atom .other
private def item : Part := .atom .item
private def cursor (at_ : Number Mark) := Payload.tuple [owner,.word at_]
private def token (v : Part) (m : Number Mark) := (Payload.tuple [v,other,.word m]).symbol
private def env (x : Input) : Env Mark Data where
  scalar
    | .offset => x.active.start | .next => x.active.stop.toUInt64 | .mode => x.mode.code
  object
    | .active => x.active.t.owner | .other => x.other | .item => x.active.visit.output
  policy := x.active.policy
  memory _ := x.active.mem
private abbrev world := World.structured env
private def reader (p : Checked) : Reader world p where primitive := structured? env

def start? (k : Mode) (p : Checked) (q : CheckedProc) : Option (Implementation (start k) p q) := do
  let out := token (cursor (.lit 0)) (.lit k.code)
  let c ← (reader p).check q #[owner.symbol,other.symbol,.vacant] #[.vacant,.vacant,out] true
  return ⟨c.cost,c.executes⟩

private def swapped (x : Input) := decide (x.mode=.right)
private abbrev branch (b) := world ∘ (Subtype.val : Sample swapped b → Input)
private def pattern (b : Bool) : Pattern Mark Part :=
  let iter := token (cursor (.ref .offset)) (.ref .mode)
  ⟨#[iter,.vacant,.vacant],true,if b then #[.vacant,other.symbol,owner.symbol]
    else #[.vacant,owner.symbol,other.symbol],0⟩
private theorem meaning (b) (x : Sample swapped b) :
    (pattern b).eval (branch b x)=close x.val := by
  have h : decide (x.val.mode=.right)=b := x.property
  cases b
  · simp only [close,if_neg (of_decide_eq_false h)];rfl
  · simp only [close,if_pos (of_decide_eq_true h)];rfl
private theorem right (k : Mode) : (k.code==4)=decide (k=.right) := by cases k <;> decide
private def path (p : Checked) (b) : Reader (branch b) p :=
  {(reader p).specialize Subtype.val with
    compare op a v := match op,a,v with
      | .eq,.ref .mode,.lit n =>
        if h : n=4 then some ⟨b,fun x => by subst n;exact (right x.val.mode).trans x.property⟩ else none
      | _,_,_ => none}
def close? (p : Checked) (q : CheckedProc) : Option (Implementation close p q) :=
  let c : Cases close Bool Mark Part p := ⟨[false,true],by decide,swapped,branch,pattern,meaning,path p⟩
  c.certify? q

private abbrev borrowing := world ∘ (Subtype.val : Held → Input)
private def restored := cursor (.ref .next)
private def worker (p : Checked) : Summarize borrowing p := fun q f m => do
  if h : f=#[item.symbol,.vacant] ∧ m=0 then
    let c ← SetScan.Owning.resume? p q
    return ⟨true,#[.vacant,restored.symbol],0,c.cost,false,fun x => by
      rw [h.1,h.2];exact c.executes ⟨x.val.active,x.property⟩,by intro z;contradiction⟩
  none
def resume? (p : Checked) (q : CheckedProc) : Option (Implementation resume p q) := do
  let r : Reader borrowing p := {(reader p).specialize Subtype.val with worker:=worker p}
  let c ← r.check q #[token item (.ref .mode),.vacant] #[.vacant,token restored (.ref .mode)] true
  return ⟨c.cost,c.executes⟩
end Edge
end Vive.Core.Reference.Library.WordSet.Algebra
