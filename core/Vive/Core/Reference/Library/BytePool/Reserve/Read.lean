-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Reserve.Model
import Vive.Core.Reference.Library.Collection.Capacity.Laws
import Vive.Core.Reference.Library.Collection.Delegate

namespace Vive.Core.Reference.Library.BytePool.Reserve
open Adapter Machine
abbrev Phase := Bool × Bool
def which (x : Input) : Phase := (x.rows.ok,x.arena.ok)
abbrev Sample := Adapter.Sample which
inductive Data where | rows | arena | more | grown deriving DecidableEq
abbrev Part := Payload Bool Data
abbrev Slot := Symbol Bool Part

def env (k : Phase) (y : Sample k) : Env Bool Data :=
  let x := y.val
  {object
    | .rows => x.pool.rows
    | .arena => x.pool.data
    | .more => .buffer x.rows.cap (x.pool.entries.map Entry.record)
    | .grown => .buffer x.arena.cap (x.pool.bytes.map Value.octet)
   memory
    | 0 => x.mem
    | 1 => x.rows.mem
    | _ => x.arena.mem
   scalar:=fun b=>if b then x.size else x.count,policy:=x.policy,units:=0}

abbrev world (k : Phase) := World.structured (env k)
def size (b : Bool) : Slot := .word (.ref b)
def cells (v : Data) (b : Bool) : Template Bool Part := #[.object (.atom v),size b]
def frame_ (d r : Data) : Template Bool Part :=
  #[.object (.tuple [.atom d,.atom r]),size false,size true]
def pattern (k : Phase) : Pattern Bool Part :=
  ⟨frame_ .arena .rows,k.1 && k.2,frame_ (if k.1 then .grown else .arena) .more,if k.1 then 2 else 1⟩

theorem meaning (k : Phase) (y : Sample k) : (pattern k).eval (world k y)=y.val.spec := by
  have a : y.val.rows.ok=k.1 := congrArg Prod.fst y.property
  have b : y.val.arena.ok=k.2 := congrArg Prod.snd y.property
  unfold Input.spec Input.ok Input.memory Input.result
  rw [a,b]
  obtain ⟨r,v⟩ := k;cases r <;>rfl

private def vector? [DecidableEq Instr] :=
  Collection.Delegate.lift (Collection.Capacity.spec .vector mode) Collection.Capacity.Request.input
    (Collection.Capacity.exact .vector mode (by intro no; contradiction))

private def worker? [DecidableEq Instr] (k : Phase) (p : Checked) :
    Summarize (world k) p := fun q s m =>
  let rows := Collection.Delegate.service 0 ⟨cells .rows false,k.1,cells .more false,1⟩
    (env:=world k) (fun y=>y.val.first) (fun _=>Nat.le_refl _) (fun y=>by
      have ok : y.val.rows.ok=k.1 := congrArg Prod.fst y.property
      rw [←ok];rfl) (vector? p)
  let bytes := Collection.Delegate.service 1 ⟨cells .arena true,k.2,cells .grown true,2⟩
    (env:=world k) (fun y=>y.val.second) (fun _=>Nat.le_refl _) (fun y=>by
      have ok : y.val.arena.ok=k.2 := congrArg Prod.snd y.property
      rw [←ok];rfl) (vector? p)
  rows q s m <|> bytes q s m

def paths [DecidableEq Instr] (p : Checked) : Cases Input.spec Phase Bool Part p :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],by intro k;obtain ⟨a,b⟩ := k;cases a <;>cases b <;>decide,
    which,world,pattern,meaning,fun k => {worker:=worker? k p,primitive:=structured? (env k)}⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (paths p).certify? q

end Vive.Core.Reference.Library.BytePool.Reserve
