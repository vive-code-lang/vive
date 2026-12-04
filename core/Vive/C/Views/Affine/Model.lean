-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Route
import Vive.C.Views.Affine.Guard

/-! Interpret the column traversal, keeping the count and column
    in private loop variables. Each lap binds the column before
    its actions. Leaving the scope early retains all edits. -/
namespace Vive.C.Views.Affine
open Mapping (Timed)

inductive End where
  | more (slots : Slots) (heap : Heap)
  | exit (frame : Frame)

def next (key : String) (rest : Slots → Heap → Timed End) (f : Frame) :=
  if f.label = key then rest f.slots f.heap else ⟨0,some (.exit f)⟩

def Action.run (a : Action) (k : String) (host : ByteIO.Host) (vars : Vars) (s : Slots) (heap : Heap) : Timed Frame :=
  match (a.block k).eval vars s heap host with
  | some (.running f) => ⟨1,some f⟩
  | _ => .invalid

def Sequence.run (path : Sequence find w l xs) (host : ByteIO.Host) (s : Slots) (heap : Heap) : Timed End :=
  match path with
  | .stop _ => ⟨0,some (.more s heap)⟩
  | .jump _ tail => (tail.run host s heap).next
  | .row _ k a _ _ _ _ tail => (a.run k host w.vars s heap).bind (next k (tail.run host))
  | .invoke k _ _ _ child tail => (child.run s heap).bind (next k (tail.run host))

def Route.begin (r : Route find w p) (host : ByteIO.Host) (s : Slots) (heap : Heap) (i : UInt64) : Timed End :=
  match putWord w.vars s p.cursor i with
  | none => .invalid
  | some u => (r.code.run host u heap).charge r.pre.toNat

def Route.walk (r : Route find w p) (host : ByteIO.Host) (i : UInt64) (s : Slots) (heap : Heap) : Nat → Timed Frame
  | 0 => ⟨r.pre.toNat,(putWord w.vars s p.cursor i).map (fun slots => ⟨p.exit,slots,heap⟩)⟩
  | n+1 => (r.begin host s heap i).bind fun end_ =>
    match end_ with
    | .exit f => ⟨0,some f⟩
    | .more v m => (r.walk host (i+1) v m n).charge (!r.pre).toNat

def Loop.run (p : Loop) (find : Program.Resolver) (w : Worker) (host : ByteIO.Host) (f : Frame) (count : UInt64) :=
  match route? find w p with
  | none => Timed.invalid
  | some r => r.walk host 0 f.slots f.heap count.toNat

end Vive.C.Views.Affine
