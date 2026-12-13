-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Sparse.Sweep

/-! Clearing a map retains its mask and backing. The sparse sweep
    disposes each bucket as a record, including its nested owners. -/
namespace Vive.Core.Reference.Library.MapInto.Clear
open Adapter

structure Request where
  buckets : Sparse.Row
  mask : UInt64
  fits : buckets.length < UInt64.size
  policy : RunPolicy
  mem : Memory

def spec (x : Request) : Call :=
  let map (row : Value) := #[some (.record [row,.word x.mask])]
  ⟨map (Sparse.entry 0 x.buckets),x.mem,x.policy,Sparse.count x.buckets,true,
   map (Sparse.blank x.buckets.length),Sparse.dispose x.buckets x.mem⟩

private def env (x : Request) : Env Unit Bool where
  scalar _ := x.mask
  object cleared := if cleared then Sparse.blank x.buckets.length else Sparse.entry 0 x.buckets
  units := Sparse.count x.buckets
  policy := x.policy
  memory t := if t=0 then x.mem else Sparse.dispose x.buckets x.mem

private abbrev world := World.structured env
private def owner (cleared : Bool) : Structured Unit Bool :=
  #[.object (.tuple [.atom cleared,.word (.ref ())])]
private def row (cleared : Bool) : Structured Unit Bool := #[.object (.atom cleared)]

private def clear (c : Sparse.Sweep.Certificate q) : Summary world p (entry world q (row false)) 0 :=
  ⟨true,row true,1,⟨5,7⟩,false,fun x => by
    change Returns _ _ (5+7*Sparse.count x.buckets) _ _ _ _ _
    rw [Nat.add_comm 5]
    exact c.sweeps x.fits,by intro h;contradiction⟩

private def reader [DecidableEq Instr] (p : Checked) : Reader world p where
  worker q f m := do
    if h : f=row false ∧ m=0 then return h.1 ▸ h.2 ▸ clear (← Sparse.Sweep.certify? q).down
    none
  primitive := structured? env

def paths [DecidableEq Instr] (p : Checked) : Family spec Unit Unit (Payload Unit Bool) p :=
  ⟨[()],by rintro ⟨⟩;decide,fun _ => Request,fun _ => id,fun x => ⟨(),x,rfl⟩,
   fun _ => world,fun _ => ⟨owner false,true,owner true,1⟩,fun _ _ => rfl,fun _ => reader p⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (paths p).certify? q

end Vive.Core.Reference.Library.MapInto.Clear
