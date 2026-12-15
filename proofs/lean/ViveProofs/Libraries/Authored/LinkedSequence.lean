-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Allocation
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Linked

/-! An arbitrary history of pushes, pops, reservations and clears
    from a captured list constructor agrees with the sequence
    semantics. The managed directory survives every refusal. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core Reference.Library.Collection

namespace Linked
open Reference.Library.Collection.Linked
variable {lib : Inventory files}
private def name (push back : Bool) := (if push then "list_push_" else "list_pop_") ++ if back then "back" else "front"
structure Lifecycle (lib : Inventory files) (ty : Ty) where
  init : Worker lib "list_init" [ty] Catalog.Allocation.list
  push : (b : Bool) → Worker lib (name true b) [ty] (.ofCounted (Methods.Linked.insert (.push b)))
  pop : (b : Bool) → Worker lib (name false b) [ty] (.ofCounted (Methods.Linked.Consuming.remove (.pop false b)))
  reserve : Worker lib "list_reserve" [ty] (.ofCounted Methods.Linked.reserve)
  clear : Worker lib "list_clear" [ty] (.ofCounted Methods.Linked.clear)
def lifecycle (lib : Inventory files) (ty : Ty) : Result (Lifecycle lib ty) := do
  let init ← Worker.read lib _ [ty] _
  let push ← Worker.both (fun b => Worker.read lib (name true b) [ty] (.ofCounted (Methods.Linked.insert (.push b))))
  let pop ← Worker.both (fun b => Worker.read lib (name false b) [ty] (.ofCounted (Methods.Linked.Consuming.remove (.pop false b))))
  return ⟨init,push,pop,← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _⟩
namespace Lifecycle
variable (w : Lifecycle lib ty)
def issue (c : Command) : Reference.Library.Adapter.Call → Prop := match c with
  | .push b _ => (w.push b).runs | .pop b => (w.pop b).runs | .reserve _ => w.reserve.runs | .clear => w.clear.runs
theorem executes (x : Owned) (c : Command) : w.issue c (Command.spec x c) := by
  cases c
  · rw [←Command.add]; exact (w.push _).executes _
  · rw [←Command.take]; exact (w.pop _).executes _
  · rw [←Command.space]; exact w.reserve.executes _
  · rw [←Command.empty]; exact w.clear.executes _
def runs (x : Owned) : List Command → Prop
  | [] => True | c::cs => w.issue c (Command.spec x c) ∧ runs (c.perform x) cs
theorem history (x : Owned) (cs : List Command) : w.runs x cs := by
  induction cs generalizing x with
  | nil => exact True.intro
  | cons c cs ih => exact ⟨w.executes _ c,ih _⟩
theorem created (r : Creation.Request) (h : (Creation.spec r).ok) : w.init.runs (Creation.expected r h) := by
  rw [←Creation.exact h]; exact w.init.executes (Creation.input r)
theorem session (r : Creation.Request) (h : (Creation.spec r).ok) (cmds : List Command) :
    let x := Creation.made r h
    let out := Command.run x cmds
    w.init.runs (Creation.expected r h) ∧ w.runs x cmds ∧ out.arena.Managed out.items out.free ∧
      out.contents=Command.sequence [] (Command.replies x cmds) :=
  ⟨w.created r h,w.history _ _,(Command.run _ _).managed,Command.result _ _⟩
theorem reuse (x : Owned) (b side : Bool) (v : Reference.Value) (picked : pick b x.items=some n) :
    let rest := x.pop b
    let out := rest.push side v
    w.runs x [.pop b,.push side v] ∧ rest.available ∧ out.items=attachEnd rest.items side ⟨n.id,v⟩ ∧
      out.free=x.free ∧ out.arena.cap=x.arena.cap ∧ out.arena.top=x.arena.top ∧ out.mem=x.mem :=
  ⟨w.history _ _,x.reuse picked side v⟩
theorem cleared (x : Owned) :
    let out := Clear.clear x
    w.clear.runs (Clear.spec x.full) ∧ out.items=[] ∧ out.free=freeList x.items x.free ∧
      out.mem=Clear.memory x.mem x.items ∧ out.arena.cap=x.arena.cap :=
  ⟨w.clear.executes _,rfl,rfl,rfl,(Clear.stable _ _).1⟩
end Lifecycle
end Linked

end ViveProofs.Libraries.Authored
