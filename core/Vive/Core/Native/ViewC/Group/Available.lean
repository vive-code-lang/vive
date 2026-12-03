-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing

/-! A dispatch can inspect the length of a view before the source
    executes its first byte transfer. Follow the live input through
    calls and prove the descriptor still occupies the same slot. -/
namespace Vive.Core.Native.ViewC.Group
variable {p : Checked}

def supplied (f : Member p texts) (i : Nat) :=
  (f.proc.decl.args[i]?).any (fun a => a.live && a.ty.isByteView)

inductive Available (f : Member p texts) (view : C.Scalar.Place) : Prop where
  | input (bound : C.Views.view? f.worker.vars view = some i) (given : supplied f i)
      (kept : Transfers.Retention p [(f.key.1,i)])

def available? (f : Member p texts) (view : C.Scalar.Place) : Option (PLift (Available f view)) :=
  match bound : C.Views.view? f.worker.vars view with
  | none => none
  | some i => do
    if h : supplied f i then
      let keep ← (Transfers.Retention.inspect p [(f.key.1,i)]).toOption
      return ⟨.input bound h keep⟩
    none
abbrev Accessible (f : Member p texts) (limits : List C.Views.Tiling.Limit) :=
  ∀ l ∈ limits, Available f l.view

def availableAll? (f : Member p texts) : (ls : List C.Scalar.Place) → Option (PLift (∀ v ∈ ls, Available f v))
  | [] => some ⟨by simp⟩
  | l::ls => do
    let h ← available? f l
    let rest ← availableAll? f ls
    return ⟨by
      intro item mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact h.down
      · exact rest.down item mem⟩

def accessible? (f : Member p texts) (limits : List C.Views.Tiling.Limit) : Option (PLift (Accessible f limits)) := do
  let h ← availableAll? f (limits.map C.Views.Tiling.Limit.view)
  return ⟨fun _ mem => h.down _ (List.mem_map_of_mem mem)⟩

inductive FirstLimit (f : Member p texts) (i : Nat) : Prop where
  | retained (held : Transfers.Retention p [(f.key.1,i)])
  | vacant (no : (f.proc.decl.args[i]?).any (·.live) = false)

def firstLimit? (f : Member p texts) (i : Nat) : Option (PLift (FirstLimit f i)) := do
  if h : (f.proc.decl.args[i]?).any (·.live) = false then return ⟨.vacant h⟩
  return ⟨.retained (← (Transfers.Retention.inspect p [(f.key.1,i)]).toOption)⟩

end Vive.Core.Native.ViewC.Group
