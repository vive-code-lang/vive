-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Surface

/-- A stateful frontend pass aborts at the first diagnostic. Keep the result and
    state in one allocation on its hot path. Only successful state escapes. -/
abbrev Pass (σ : Type) := EStateM String σ

instance : MonadLift (Except String) (Pass σ) where
  monadLift x := fun s => match x with
    | .ok a => .ok a s
    | .error e => .error e s

@[inline] def Pass.finish (p : Pass σ α) (s : σ) : Except String (α × σ) :=
  match p s with
  | .ok a s => .ok (a,s)
  | .error e _ => .error e

/-- Evaluate independent work concurrently and collect diagnostics in source order. -/
def orderedMap (xs : Array α) (f : α → Except String β) : Except String (Array β) :=
  if xs.size ≤ 4 then xs.mapM f else Id.run do
    let mut jobs := #[]
    for i in [:xs.size:4] do
      let slice := xs.extract i (i+4)
      jobs := jobs.push (Task.spawn fun _ => slice.mapM f)
    return do
      let mut out := #[]
      for job in jobs do out := out ++ (← job.get)
      return out

end Vive.Surface
