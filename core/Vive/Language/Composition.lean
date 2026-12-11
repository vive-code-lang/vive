-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Language.Program

/-! Compose independent families of rules with a product, or park a
whole capability on one side of a cut. The runtime uses the same splits and joins. -/

namespace Vive.Language

/-- The two result arms independently retain or rule out reachability. -/
def mapArms (pack : α → β) (arms : Option α × Option α) : Option β × Option β :=
  (arms.1.map pack, arms.2.map pack)

theorem pick_mapArms (f : α → β) (arms : Option α × Option α) (b : Bool) :
    pick (mapArms f arms) b = (pick arms b).map f := by cases b <;> rfl

end Vive.Language

namespace Vive.Link

open Language

/-- Split each component, then group states by side of the split. -/
def splitBoth (sa : Option (α × α)) (sb : Option (β × β)) :
    Option ((α × β) × (α × β)) := do
  let (al, ar) ← sa
  let (bl, br) ← sb
  return ((al, bl), (ar, br))

def joinBoth (ja : Option α) (jb : Option β) : Option (α × β) := do
  return (← ja, ← jb)

def rules (a : Rules T A C) (b : Rules U B K) : Rules (T × U) (Sum A B) (C × K) where
  prim
    | .inl op, (t, u) => (a.prim op t).map (mapArms (·, u))
    | .inr op, (t, u) => (b.prim op u).map (mapArms (t, ·))
  split cut s := splitBoth (a.split cut.1 s.1) (b.split cut.2 s.2)
  join cut l r := joinBoth (a.join cut.1 l.1 r.1) (b.join cut.2 l.2 r.2)
  fits s t := a.fits s.1 t.1 && b.fits s.2 t.2

end Vive.Link

namespace Vive.Frame

open Language

inductive Cut (C : Type) where
  | left
  | right
  | inner (cut : C)
  deriving DecidableEq, Repr

def splitAt (split : C → A → Option (A × A)) : Cut C → Option A →
    Option (Option A × Option A)
  | .left, x => some (x, none)
  | .right, x => some (none, x)
  | .inner _, none => some (none, none)
  | .inner k, some x => (split k x).map fun (l,r) => (some l,some r)

def joinAt (join : C → A → A → Option A) : Cut C → Option A → Option A →
    Option (Option A)
  | .left, x, none => some x
  | .right, none, x => some x
  | .inner _, none, none => some none
  | .inner k, some x, some y => (join k x y).map some
  | _, _, _ => none

def rules (r : Rules T Op C) : Rules (Option T) Op (Cut C) where
  prim op t := t.bind fun t => (r.prim op t).map (mapArms some)
  split := splitAt r.split
  join := joinAt r.join
  fits
    | none, none => true
    | some s, some t => r.fits s t
    | _, _ => false

end Vive.Frame
