-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Route

/-! The guard is a comparison of unsigned lengths and fits of whole
    input and output elements. The loop index names an element, with
    byte offsets formed by multiplying it by the respective widths. -/
namespace Vive.C.Views.Mapping

structure Job extends Copy.Job where
  cap : Option UInt64

def Job.size (j : Job) (p : Plan) := j.count.toNat / p.guard_.iw

def Job.fits (j : Job) (p : Plan) :=
  p.guard_.minimum ≤ j.size p ∧ j.count = j.input.len ∧ j.count.toNat % p.guard_.iw = 0 ∧
    j.size p ≤ j.output.len.toNat / p.guard_.ow
instance : Decidable (Job.fits j p) := by unfold Job.fits; infer_instance

def Binding.value (b : Binding) (vars : Vars) (s : Slots) : Option (Option UInt64) :=
  match b.captured with
  | none => some none
  | some (_,x) => (readName vars s x).map some

def Range.admits (g : Range) (vars : Vars) (s : Slots) : Option Bool :=
  match g.bound with
  | none => some true
  | some (name,n) => (readName vars s name).map (· ≤ n)

def Range.short (g : Range) (bytes capacity : Nat) : Bool :=
  if g.iw == g.ow then capacity < bytes else capacity / g.ow < bytes / g.iw

def Plan.open? (p : Plan) (vars : Vars) (s : Slots) : Option (Option Job) := do
  let n ← readName vars s p.guard_.size
  if n.toNat / p.guard_.iw < p.guard_.minimum then return none
  if (← readName vars s p.guard_.read) ≠ 0 then return none
  if (← readName vars s p.guard_.written) ≠ 0 then return none
  let src ← getView vars s (.name p.guard_.source)
  if n ≠ src.len then return none
  if n.toNat % p.guard_.iw ≠ 0 then return none
  let dst ← getView vars s (.name p.guard_.target) true
  if p.guard_.short n.toNat dst.len.toNat then return none
  unless ← p.guard_.admits vars s do return none
  return some ⟨⟨src,dst,n⟩,← p.binding.value vars s⟩

end Vive.C.Views.Mapping
