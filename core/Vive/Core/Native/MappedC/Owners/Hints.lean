-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context

/-! Propose initialization, outstanding allocation counts and a
forwarded value at each label. All the proposed data are checked
on each incoming transfer, including allocator refusal. -/
namespace Vive.Core.Native.MappedC.Owners

open Bodies (Context)
open Vive.C.Mapped.Owners (Setup)
open Vive.C.Mapped.Body (Block)

structure LastWrite where
  owner : Nat
  index : UInt64
  value : Arg
  deriving DecidableEq, Repr

structure Hint where
  live : List (Nat × Contents) := []
  last : Option LastWrite := none
  deriving DecidableEq, Repr, Inhabited

abbrev Table := List (Nat × Hint)

def Hint.forget (h : Hint) (dst : Nat) : Hint := ⟨h.live.filter (·.1 != dst),none⟩
def Hint.reset (h : Hint) : Hint := {h with last := none}
def Hint.put (h : Hint) (dst : Nat) (plan : Contents) (last : Option LastWrite := none) : Hint :=
  ⟨(dst,plan)::(h.forget dst).live,last⟩

def allocationMode (b : Block) : Setup := match b with
  | .owner (.allocate kind ..) => kind
  | _ => {flavor := .zeroed}

private def choices (h : Hint) (b : Block) : Instr → Table
  | .step (.alloc d (.lit size)) y n =>
    [(y,h.put d (.new (allocationMode b) size.toNat)),(n,h.reset)]
  | .step (.fromWords d xs) y n => [(y,h.put d (.bare .zeroed xs.length)),(n,h.reset)]
  | .step (.move src dst) y _ =>
    match h.live.lookup src with
    | none => [(y,h.reset)]
    | some p => [(y,(h.forget src).put dst p)]
  | .step (.drop d) y _ => [(y,h.forget d)]
  | .step (.store d (.lit i) x) y n =>
    match h.live.lookup d with
    | none => []
    | some p =>
      if i.toNat < p.count then [(y,h.put d (p.store i.toNat) (some ⟨d,i,x⟩)),(n,h.reset)] else [(n,h.reset)]
  | .step (.load _ d (.lit i)) y n =>
    match h.live.lookup d with
    | none => []
    | some p => if i.toNat < p.count then [(y,h.reset),(n,h.reset)] else [(n,h.reset)]
  | .step _ y n => [(y,h.reset),(n,h.reset)]
  | .jump y => [(y,h.reset)]
  | _ => []

private partial def propose (w : Context) (pending seen : Table) : Table :=
  match pending with
  | [] => seen
  | (pc,h)::todo =>
    if (seen.lookup pc).isSome then propose w todo seen else
      let more := match w.proc.code[pc]?,w.worker.fetch (C.label pc) with
        | some i,some b => choices h b i
        | _,_ => []
      propose w (more ++ todo) ((pc,h)::seen)

def hints (w : Context) := propose w [(0,{})] []

def plans (t : Table) (pc : Nat) := (t.lookup pc).getD {}

def count (t : Table) (pc : Nat) := (plans t pc).live.length
def used (t : Table) (pc : Nat) := ((plans t pc).live.map (·.2.count)).sum
def last (t : Table) (pc : Nat) := (plans t pc).last

def live (t : Table) (pc : Nat) : Bodies.Row :=
  (plans t pc).live.map fun (i,p) => (i,.owner p)

def extend (w : Context) (t : Table) : Context :=
  {w with rows := w.rows.mapIdx fun pc row => row.filter (·.2 != .fullOwner) ++ live t pc}

def clear (t : Table) (pc : Nat) := count t pc = 0 ∧ used t pc = 0
def same (t : Table) (pc dest : Nat) := count t dest = count t pc ∧ used t dest = used t pc
def more (t : Table) (pc dest n : Nat) := count t dest = count t pc+1 ∧ used t dest = used t pc+n
def flow (t : Table) (pc dest : Nat) := same t pc dest ∧ last t dest = none
instance : Decidable (clear t pc) := by unfold clear; infer_instance
instance : Decidable (same t pc dest) := by unfold same; infer_instance
instance : Decidable (more t pc dest n) := by unfold more; infer_instance
instance : Decidable (flow t pc dest) := by unfold flow; infer_instance

def passage (t : Table) (pc : Nat) : Instr → Prop
  | .step _ y n => flow t pc y ∧ flow t pc n
  | .jump y => flow t pc y
  | _ => False
instance : Decidable (passage t pc i) := by cases i <;> unfold passage <;> infer_instance

end Vive.Core.Native.MappedC.Owners
