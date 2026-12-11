-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LenderNames
import Vive.Core.Typing.Operands

/-! Resolve lexical lenders in the caller's frame or at a call's actual positions. -/
namespace Vive.Core.Typing

abbrev Roots := LoanOrigin Nat (Option Nat)

-- Build the name list only for a slot with origins and share it across those roots.
@[macro_inline] def origins (names : List String) (where_ : Nat → Nat) (s : Slot) : Option Roots :=
  s.origins.map fun o =>
    let slots := names
    Id.run (o.mapM (pure ∘ where_ ∘ slots.idxOf) (fun _ => none))

def Env.roots (g : Env) (i : Nat) := origins (g.caller.slots.map (·.name)) id (g.slot i)

def formalRoots (q : Proc) (args : List Nat) (s : Slot) :=
  origins (q.args.map (·.name)) (fun i => args[i]?.getD args.length) s

/-- An entry or exit resolves all named lenders in the same frame.
    An absent name has the ordinal just past the declared slots. -/
abbrev Env.rootReader (g : Env) : {read : Nat → Option Roots // read = g.roots} :=
  ⟨g.roots,rfl⟩

@[inline] private def indexRoots (g : Env) : {read : Nat → Option Roots // read = g.roots} :=
  -- Capture the lookup itself. A thunk returning a bare function can build the frame at each use.
  let pos := deferredIndex fun _ => Check.withSlotPositions g.caller.slots g.slots.size Analysis.NameIndex.mk
  ⟨fun i => (g.slot i).origins.map fun o => Id.run (o.mapM (pure ∘ pos.get.get) (fun _ => none)), by
    have same : pos.get.get = (g.caller.slots.map (·.name)).idxOf := by
      funext n
      change g.caller.slots.findIdx (·.name == n) = _
      simp only [List.idxOf,List.findIdx_eq_getD_findIdx?,List.findIdx?_map,List.length_map,Function.comp_def]
    funext i
    rw [same]
    rfl⟩

@[csimp] private theorem rootReader_eq : Env.rootReader = indexRoots := by
  funext g
  exact Subtype.ext (indexRoots g).property.symm

end Vive.Core.Typing
