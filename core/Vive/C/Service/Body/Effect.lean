-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.State

/-! One C service label can depend on a launch decision. The
continuation consumes exactly the result of that decision. -/
namespace Vive.C.Service.Body
open Runtime.Service (RunOptions)

inductive Effect (α : Type) where
  | fixed (result : α)
  | branch (take : Bool → α)
  | allocate (tag : Option Tag) (take : Bool → α)
  | channel (take : Bool → α)
  | cancel (take : Bool → α)
  | submit (take : Bool → Bool → α)

def admits (c : RunOptions) (tag : Option Tag) : Bool :=
  c.allocation && tag.all (fun (bank,epoch) => c.deny != some (bank.toNat,epoch.toNat))

def Effect.run (c : RunOptions) : Effect α → α
  | .fixed out => out
  | .branch f => f c.branch
  | .allocate tag f => f (admits c tag)
  | .channel f => f c.channelIO
  | .cancel f => f c.cancel
  | .submit f => f c.deliver c.ack

def Effect.map (g : α → β) : Effect α → Effect β
  | .fixed out => .fixed (g out)
  | .branch f => .branch (g ∘ f)
  | .allocate k f => .allocate k (g ∘ f)
  | .channel f => .channel (g ∘ f)
  | .cancel f => .cancel (g ∘ f)
  | .submit f => .submit (fun deliver ack => g (f deliver ack))

@[simp] theorem Effect.run_map (x : Effect α) : (x.map g).run cfg = g (x.run cfg) := by cases x <;> rfl

end Vive.C.Service.Body
