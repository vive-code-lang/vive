-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Bridge.Arms
import Vive.Core.Reference.Interleaving.Waiting.Network.Control

/-! # Static rules for compatible worker actions

    Check the protocol operations at each pair of active leaves
    using the reachable publication state and reader frontiers. -/
namespace Vive.Core.Reference.Interleaving.Agreement

namespace Exchanges
open Vive.Language (Runtime)

def next (rt : Runtime X A C E G) (op : A) (x : X) (g : G) (e : E) :=
  match rt.prim op x g e with
  | some (.next b y h) => some (b,y,h)
  | _ => none

def check [DecidableEq X] [DecidableEq G] (a : Runtime X A C E G) (o v : A) (e : E) (i j : X) (g : G) :=
  match next a o i g e,next a v j g e with
  | some (x,u,h),some (y,z,k) =>
    match next a v j h e with
    | some (r,t,n) => decide ((r,t) = (y,z) ∧ next a o i k e = some (x,u,n))
    | none => false
  | _,_ => true

end Exchanges

namespace FIFO
def localTest : Vive.Channel.Op → Bool
  | .matches _ | .wasClosed => true
  | _ => false

def directed : Vive.Channel.Op → Vive.Channel.Op → Bool
  | .send true _,.recv true _ | .close .tx,.recv true _ | .close .tx,.close .rx => true
  | o,_ => localTest o

def eligible (o v : Vive.Channel.Op) := directed o v || directed v o

def shape : Vive.Channel.Op → Vive.Channel.Op
  | .send block _ => .send block (.word 0)
  | o => o

end FIFO

namespace Operators
open Waiting.Network (Reader pub)

def normalized : Vive.Standard.Op → Vive.Standard.Op
  | .inl (.channel op) => .inl (.channel (FIFO.shape op))
  | op => op

def rule (g : Vive.Publish.Raw 3) (s t : Reader) : Vive.Standard.Op → Vive.Standard.Op → Bool
  | .inl (.channel l),.inl (.channel r) => FIFO.eligible l r
  | .inl _,.inl _ => false
  | .inr (.inl l),.inr (.inl r) => Exchanges.check pub l r 1 s t g
  | .inr (.inr _),.inr (.inr _) => false
  | _,_ => true

def pair (g : Vive.Publish.Raw 3) (s t : Reader) (l r : Vive.Standard.Op) :=
  rule g s t (normalized l) (normalized r)

end Operators

def frameStep : Instr → Bool
  | .step (.protocol _) .. | .step (.bank _) .. | .step .joinStart .. => false
  | _ => true

def along (l r : Instr) := (l matches .step (.protocol _) ..) && frameStep r

def pair (p : Checked) (g : Vive.Publish.Raw 3) (s t : Waiting.Network.Reader) (l r : Instr) :=
  (along l r || along r l) || ((Bridge.Arms.isolated p l || Bridge.Arms.isolated p r) ||
    match l,r with
    | .step (.protocol x) ..,.step (.protocol y) .. => Operators.pair g s t (Typing.authority x) (Typing.authority y)
    | _,_ => false)

open Waiting.Network (Reader Cursor)

structure Point where
  instruction : Instr
  reader : Reader

def points (p : Checked) : Waiting.Network.Cursor → List Point
  | .run name pc r _ => (Waiting.Network.bodies p name).filterMap (fun q => q.code[pc]?.map (fun ins => ⟨ins,r⟩))
  | .join _ _ _ _ l r => points p l ++ points p r
  | .done .. | .fault => []

def legal (p : Checked) (g : Vive.Publish.Raw 3) : Waiting.Network.Cursor → Bool
  | .join _ _ _ _ l r => legal p g l && legal p g r &&
      (points p l).all (fun x => (points p r).all fun y => pair p g x.reader y.reader x.instruction y.instruction)
  | _ => true

def compatible (p : Checked) (s : Waiting.Network.State) := legal p s.2.history s.1

end Vive.Core.Reference.Interleaving.Agreement
