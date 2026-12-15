-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Paired
import Vive.Core.Native.ViewC.Group.Occupancy

/-! At the retained source PC, the optional lane prefix reads
    initialized words and a live view. Its internal C statement
    correspondence is checked on the complete parsed worker. -/
namespace Vive.Core.Native.ViewC.Lanes
open Group (Member occupiedSlot)
open C.Views.Lanes (Limit Plan Shape)

def readable (f : Member p texts) (pc : Nat) : Limit → Prop
  | .fixed _ => True
  | .arg k => (C.Views.word? f.worker.vars k).any (fun i => decide (occupiedSlot f pc i .word))
instance : Decidable (readable f pc l) := by cases l <;> unfold readable <;> infer_instance

abbrev supplies (f : Member p texts) (pc : Nat) (shape : Shape f.worker plan) :=
  occupiedSlot f pc shape.pos.source .bytes ∧ occupiedSlot f pc shape.pos.cursor .word ∧ readable f pc plan.range.limit ∧
    (plan.target.isSome → occupiedSlot f pc shape.acc .word)

abbrev paired (f : Member p texts) (pc : Nat) (shape : C.Views.Lanes.Paired.Shape f.worker plan c) :=
  occupiedSlot f pc shape.src .bytes ∧ occupiedSlot f pc (shape.pos .cursor) .word ∧ readable f pc plan.range.limit ∧
    ∀ b ∈ [false,true], occupiedSlot f pc (shape.pos (.total b)) .word

inductive Ready (f : Member p texts) (pc : Nat) (plan : Plan) where
  | single (ordinary : plan.counts = none) (shape : Shape f.worker plan) (inputs : supplies f pc shape)
  | counts (selected : plan.counts = some c) (shape : C.Views.Lanes.Paired.Shape f.worker plan c) (inputs : paired f pc shape)

def check (f : Member p texts) (pc : Nat) (plan : Plan) : Option (Ready f pc plan) :=
  if eq : plan.counts = none then do
    let t ← C.Views.Lanes.shape f.worker plan
    if ok : supplies f pc t then return .single eq t ok
    none
  else do
    let ⟨c,selected⟩ ← plan.counts.attach
    let t ← C.Views.Lanes.Paired.read f.worker plan c
    if ok : paired f pc t then return .counts selected t ok
    none
end Vive.Core.Native.ViewC.Lanes
