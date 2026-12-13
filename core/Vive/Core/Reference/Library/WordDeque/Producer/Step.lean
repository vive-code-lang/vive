-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Producer.Pending

/-! Check each quota branch against the same push contract, including
    refusal when a supplied pending state has exhausted its capacity. -/
namespace Vive.Core.Reference.Library.WordDeque.Producer.Step
open Adapter

structure Path where
  allowed : Bool
  grant : Bool
  deriving DecidableEq
def classify (k : Step) (r : Pending) : Path := ⟨k.enabled r.left,(k.attempt r).ok⟩
abbrev Ready (k) := Sample (classify k)
private theorem allowed (x : Ready k t) : k.enabled x.val.left = t.allowed := congrArg Path.allowed x.property
private theorem grant (x : Ready k t) : (k.attempt x.val).ok = t.grant := congrArg Path.grant x.property

inductive State where | old | next | seed | item
  deriving DecidableEq
abbrev Slot := Symbol Bool (Payload Bool State)
abbrev Frame := Structured Bool State
private def values (x : Ready k t) : Env Bool State where
  scalar next := if next then x.val.left-1 else x.val.left
  object
    | .old => x.val.deq.owner | .next => (k.attempt x.val).deq.owner
    | .seed => x.val.seed | .item => x.val.item
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else (k.attempt x.val).mem
private abbrev env (k t) := World.structured (values (k:=k) (t:=t))
private def obj (v : State) : Slot := .object (.atom v)
private def edit (k : Step) (next : Bool) : Slot :=
  let v := if next then State.next else .old
  .object (.tuple (if k = .put then [.atom v,.word (.ref next)] else [.atom v,.atom .seed,.word (.ref next)]))
private def initial (k : Step) : Frame :=
  if k = .last then #[edit k false,.vacant] else #[edit k false,obj .item,.vacant]
private def final (k : Step) : Frame :=
  if k = .last then #[.vacant,obj .next] else #[edit k true,.vacant,.word (.ref true)]
private def pattern (k : Step) (t : Path) : Pattern Bool (Payload Bool State) where
  args := initial k
  ok := t.allowed && t.grant
  out := if t.allowed && t.grant then final k else initial k
  final := if t.allowed then 1 else 0
private theorem meaning (k : Step) (t : Path) (x : Ready k t) :
    (pattern k t).eval (env k t x) = k.spec x.val := by
  simp only [pattern,Pattern.eval,spec,allowed x,grant x]
  rcases t with ⟨_ | _,_ | _⟩ <;> cases k <;> rfl

private def callIn (k : Step) : Frame := #[obj .old,obj (if k = .last then .seed else .item)]
private def callOut (k : Step) (t : Path) : Frame := if t.grant then #[obj .next,.vacant] else callIn k
private def summary (k : Step) (t : Path) (c : Implementation Push.action p proc) :
    Summary (env k t) p (entry (env k t) proc (callIn k)) 0 :=
  ⟨t.grant,callOut k t,1,⟨c.cost.fixed,0⟩,false,fun x => by
    let r := k.offered x.val
    let o := k.attempt x.val
    let args := #[some r.deq.owner,some r.item]
    have run := c.executes r
    change Returns p r.policy c.cost.fixed (Machine.frame proc args) r.mem o.ok
      (if o.ok then #[some o.deq.owner,none] else args) o.mem at run
    rw [show o.ok = t.grant from grant x] at run
    rcases t with ⟨_,_ | _⟩ <;> cases k <;> exact run,by intro h; contradiction⟩

private def compare (k : Step) (t : Path) (op : IR.Cmp) (a b : Number Bool) :
    Option (Comparison (env k t) op a b) :=
  match k,op,a,b with
  | .put,.eq,.ref false,.lit n =>
    if h : n = 0 then some ⟨!t.allowed,fun x => by
      subst n; rw [←allowed x]; exact (Bool.not_not _).symm⟩ else none
  | .clone,.lt,.lit n,.ref false =>
    if h : n = 1 then some ⟨t.allowed,fun x => by subst n; rw [←allowed x]; rfl⟩ else none
  | .last,.eq,.ref false,.lit n =>
    if h : n = 1 then some ⟨t.allowed,fun x => by subst n; rw [←allowed x]; rfl⟩ else none
  | _,_,_,_ => none

private def reader [DecidableEq Instr] (p : Checked) (k : Step) (t : Path) : Reader (env k t) p where
  worker proc f m := do
    if h : m = 0 ∧ f = callIn k then
      let c ← Push.read? p proc
      return h.1 ▸ h.2 ▸ summary k t c
    none
  primitive := structured? values
  compare := compare k t
  calculate op a b := match op,a,b with
    | .sub,.ref false,.lit n =>
      if h : n = 1 then some ⟨.ref true,fun _ => by subst n; rfl⟩ else none
    | _,_,_ => none

def paths [DecidableEq Instr] (p : Checked) (k : Step) : Cases k.spec Path Bool (Payload Bool State) p where
  all := [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]
  covers := by rintro ⟨_ | _,_ | _⟩ <;> decide
  classify := k.classify
  world := env k
  pattern := pattern k
  meaning := meaning k
  reader := reader p k

end Vive.Core.Reference.Library.WordDeque.Producer.Step
