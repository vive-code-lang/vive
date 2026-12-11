-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Language.Composition

/-! Run erased instructions for the selected task and environment.
A wait preserves the current state, including any parked frame. -/

namespace Vive.Language

inductive Effect (X G : Type) where
  | wait
  | next (outcome : Bool) (localState : X) (shared : G)
  deriving Repr

structure Runtime (X Op Cut E G : Type) where
  prim : Op → X → G → E → Option (Effect X G)
  split : Cut → X → Option (X × X)
  join : Cut → X → X → Option X

def mapEffect (packLocal : α → β) (packGlobal : γ → δ) : Effect α γ → Effect β δ
  | .wait => .wait
  | .next arm x g => .next arm (packLocal x) (packGlobal g)

inductive Machine (X Cut : Type) where
  | active (proc pc : Nat) (x : X)
  | returned (success : Bool) (x : X)
  | calling (proc yes no : Nat) (cut : Cut) (frame : X) (child : Machine X Cut)
  | joining (proc yes no : Nat) (cut : Cut) (left right : Machine X Cut)
  deriving Repr

def Machine.result? : Machine X Cut → Option (Bool × X)
  | .returned b x => some (b,x)
  | _ => none

def Machine.results (l r : Machine X Cut) : Option ((Bool × X) × (Bool × X)) := do
  return (← l.result?, ← r.result?)

structure Turn (E : Type) where
  path : List Bool := []
  branch : Bool := true
  env : E
  deriving Repr

def fetch (p : Image Op Cut) (f pc : Nat) : Option (Instr Op Cut) := p[f]?.bind (·[pc]?)

def dispatch (rt : Runtime X Op Cut E G) (e : Turn E) (f pc : Nat) (x : X) (g : G) :
    Instr Op Cut → Option (Machine X Cut × G)
  | .prim op yes no => do
      match ← rt.prim op x g e.env with
      | .wait => return (.active f pc x, g)
      | .next b y h => return (.active f (pick (yes,no) b) y, h)
  | .jump to => some (.active f to x,g)
  | .branch yes no => some (.active f (pick (yes,no) e.branch) x,g)
  | .ret b => some (.returned b x,g)
  | .tail callee => some (.active callee 0 x,g)
  | .call k callee yes no => do
      let (arg, frame) ← rt.split k x
      return (.calling f yes no k frame (.active callee 0 arg), g)
  | .fork k l r yes no => do
      let (x,y) ← rt.split k x
      return (.joining f yes no k (.active l 0 x) (.active r 0 y),g)

def step (rt : Runtime X Op Cut E G) (p : Image Op Cut) (turn : Turn E) :
    Machine X Cut → G → Option (Machine X Cut × G)
  | .active f pc x, g => do dispatch rt turn f pc x g (← fetch p f pc)
  | .returned b x, g => some (.returned b x, g)
  | .calling f yes no cut frame child, g => do
    match child.result? with
    | some (b,x) => return (.active f (pick (yes,no) b) (← rt.join cut x frame), g)
    | _ =>
      let (c,h) ← step rt p turn child g
      return (.calling f yes no cut frame c,h)
  | .joining f yes no cut l r, g => do
    match l.results r with
    | some ((bl,x),(br,y)) =>
      return (.active f (pick (yes,no) (bl && br)) (← rt.join cut x y), g)
    | none =>
      let next := {turn with path := turn.path.tail}
      if turn.path.head? == some false then
        let (r',h) ← step rt p next r g
        return (.joining f yes no cut l r',h)
      else
        let (l',h) ← step rt p next l g
        return (.joining f yes no cut l' r,h)

def run (rt : Runtime X Op Cut E G) (p : Image Op Cut) (s : Machine X Cut) (g : G) :
    List (Turn E) → Option (Machine X Cut × G)
  | [] => some (s,g)
  | e :: es => do
    let (t,h) ← step rt p e s g
    run rt p t h es

end Vive.Language

namespace Vive.Link

open Language

def runtime (a : Runtime X A C E G) (b : Runtime Y B K F W) :
    Runtime (X × Y) (Sum A B) (C × K) (E × F) (G × W) where
  prim
    | .inl op, (x, y), (g, w), (e, _) => (a.prim op x g e).map (mapEffect (·, y) (·, w))
    | .inr op, (x, y), (g, w), (_, f) => (b.prim op y w f).map (mapEffect (x, ·) (g, ·))
  split cut s := splitBoth (a.split cut.1 s.1) (b.split cut.2 s.2)
  join cut l r := joinBoth (a.join cut.1 l.1 r.1) (b.join cut.2 l.2 r.2)

variable {ar : Runtime X A C E G} {br : Runtime Y B K F W}

/-- An effect in one library keeps the other's local and shared state. -/
theorem left_effect {op : A} (y : Y) (w : W) (f : F) :
    (runtime ar br).prim (.inl op) (x,y) (g,w) (e,f) =
    (ar.prim op x g e).map (fun outcome => match outcome with
      | .wait => .wait | .next q x' g' => .next q (x',y) (g',w)) := rfl

theorem right_effect {op : B} (x : X) (g : G) (e : E) :
    (runtime ar br).prim (.inr op) (x,y) (g,w) (e,f) =
    (br.prim op y w f).map (fun outcome => match outcome with
      | .wait => .wait | .next q y' w' => .next q (x,y') (g,w')) := rfl

end Vive.Link

namespace Vive.Frame

open Language

def runtime (rt : Runtime X Op C E G) : Runtime (Option X) Op (Cut C) E G where
  prim op x g e := x.bind fun x => (rt.prim op x g e).map (mapEffect some id)
  split := splitAt rt.split
  join := joinAt rt.join

end Vive.Frame
