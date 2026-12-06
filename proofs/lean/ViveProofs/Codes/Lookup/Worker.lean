-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Lookup
import ViveProofs.Codes.Lookup.Literals
import ViveProofs.Codes.Lookup.Single

/-! Each selected implementation terminates with the reference
    packed query for the same lexical keys. -/
namespace ViveProofs.Codes.Lookup
open Vive.Core Reference
open Vive.Surface.Frame.CodeLookup.Packing (Item)

inductive Worker (p : Checked) (q : CheckedProc) where
  | indexed (kernel : Kernel p q)
  | literals (keys : Array Item) (checked : Literals.Form q keys)
  | single (keys : Array Item) (image : Single.Built) (checked : Single.Form p q keys image)

def Worker.image : Worker p q → Image
  | .indexed k => k.image
  | .literals keys _ | .single keys _ _ => Producer.generated keys

def worker? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (keys : Array Item) : Option (Worker p q) :=
  match Vive.Surface.Frame.CodeLookup.strategy keys with
  | .literals => .literals keys <$> Literals.form? q keys
  | .single t => .single keys t <$> Single.form? p q keys t
  | .indexed => .indexed <$> kernel? p q

theorem Worker.run (k : Worker p q) (a : Input) : Returns p q a (query k.image a.data) := by
  cases k with
  | indexed k => exact k.run a
  | literals _ k => exact k.run a
  | single _ _ k => exact k.run a

theorem Worker.returns_iff (k : Worker p q) (a : Input) :
    Returns p q a out ↔ query k.image a.data = out :=
  ⟨fun h => Returns.unique (k.run a) h, fun eq => eq ▸ k.run a⟩

end ViveProofs.Codes.Lookup
