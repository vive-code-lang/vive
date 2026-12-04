-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Syntax
import Vive.C.Views.Affine.Model

/-! Run the point actions in the parsed order, installing both
    coordinates on each visit. The residual labels supply the
    observation cost. An inner or outer test costs one step. -/
namespace Vive.C.Views.Rectangle
open Program (Resolver)
open Affine (Sequence)
open Mapping (Timed)

def cost : Sequence find w l xs → Nat
  | .stop _ => 0
  | .jump _ path | .row _ _ _ _ _ _ _ path | .invoke _ _ _ _ _ path => cost path + 1

structure Route (find : Resolver) (w : Worker) (p : Plan) where
  reset : String
  header : String
  update : String
  back : String
  entry : String
  body : Sequence find w entry p.body

def route? (find : Resolver) (w : Worker) (p : Plan) : Option (Route find w p) := do
  let .branch _ reset _ ← w.fetch p.fallback | none
  let .assign _ _ header ← w.fetch reset | none
  let .branch _ entry update ← w.fetch header | none
  let .assign _ _ back ← w.fetch update | none
  let body ← Affine.seq? find w entry p.body (w.blocks.length+1)
  return ⟨reset,header,update,back,entry,body⟩

def Plan.setup (p : Plan) (vars : Vars) (s : Slots) (x : Point) : Option Slots := do
  let s ← putWord vars s p.outer x.row.toUInt64
  let s ← putWord vars s p.inner 0
  putWord vars s p.inner x.col.toUInt64

def Plan.finish (p : Plan) (vars : Vars) (s : Slots) (m : Heap) (j : Job) : Option Frame := do
  let s ← putWord vars s p.outer j.rows
  return ⟨p.exit,← putWord vars s p.inner j.cols,m⟩

def Route.visit (r : Route find w p) (s : Slots) (m : Heap) (x : Point) : Option Affine.End := do
  let s ← p.setup w.vars s x
  (r.body.run Packed.portable s m).result

def Route.walk (r : Route find w p) (s : Slots) (m : Heap) : List Point → Option Affine.End
  | [] => some (.more s m)
  | x::xs => do
    match ← r.visit s m x with
    | .more s m => r.walk s m xs
    | .exit f => some (.exit f)

def Route.run (r : Route find w p) (f : Frame) (j : Job) : Option Frame := do
  match ← r.walk f.slots f.heap (j.grid.schedule p.order) with
  | .exit f => return f
  | .more s m => p.finish w.vars s m j

def Plan.run (p : Plan) (find : Resolver) (w : Worker) (f : Frame) (j : Job) : Timed Frame :=
  match route? find w p with
  | none => .invalid
  | some r => ⟨j.rows.toNat * (j.cols.toNat * (cost r.body+1) + 5) + 1,r.run f j⟩

end Vive.C.Views.Rectangle
