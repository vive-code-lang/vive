-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LenderNames
import Vive.Core.Loans.Field
import Vive.Core.Typing.Environment

/-! Resolve lexical lenders in the caller's frame or at a call's actual positions. -/
namespace Vive.Core.Typing

abbrev Roots := FrameLoan

-- Build the name list only for a slot with origins and share it across those roots.
@[macro_inline] def origins (names : List String) (where_ : Nat → Nat) (s : Slot) : Option Roots :=
  s.origins.map fun o =>
    let slots := names
    Id.run (o.mapM (pure ∘ where_ ∘ slots.idxOf) (fun _ => none))

def Env.roots (g : Env) (i : Nat) := origins (g.caller.slots.map (·.name)) id (g.slot i)

def formalRoots (q : Proc) (args : List Nat) (s : Slot) :=
  origins (q.args.map (·.name)) (fun i => args[i]?.getD args.length) s

private theorem ordinal_eq (slots : List Slot) (n : String) :
    slots.findIdx (·.name == n) = (slots.map (·.name)).idxOf n := by
  simp only [List.idxOf,List.findIdx_eq_getD_findIdx?,List.findIdx?_map,List.length_map,Function.comp_def]

@[inline] private def resolve (names : Thunk (Analysis.NameIndex Nat)) (s : Slot) : Option Roots :=
  s.origins.map fun o => Id.run (o.mapM (pure ∘ names.get.get) (fun _ => none))

/-- An entry or exit resolves all named lenders in the same frame.
    An absent name has the ordinal just past the declared slots. -/
abbrev Env.rootReader (g : Env) : {read : Nat → Option Roots // read = g.roots} :=
  ⟨g.roots,rfl⟩

@[inline] private def indexRoots (g : Env) : {read : Nat → Option Roots // read = g.roots} :=
  -- Capture the lookup itself. A thunk returning a bare function can build the frame at each use.
  let pos := deferredIndex fun _ => Check.withSlotPositions g.caller.slots g.slots.size Analysis.NameIndex.mk
  ⟨fun i => resolve pos (g.slot i), by
    have same : pos.get.get = (g.caller.slots.map (·.name)).idxOf := funext (ordinal_eq _)
    funext i
    rw [resolve,same]
    rfl⟩

@[csimp] private theorem rootReader_eq : Env.rootReader = indexRoots := by
  funext g
  exact Subtype.ext (indexRoots g).property.symm

/-- Resolve lexical formals at their actual caller slots. The array and
    ordinal reader are shared only when an argument names an origin. -/
def formalReader (q : Proc) (args : List Nat) :
    {read : Slot → Option Roots // read = formalRoots q args} :=
  let bound : Thunk (Analysis.NameIndex Nat) := deferredIndex fun _ =>
    let slots := args.toArray
    Check.withSlotPositions q.args slots.size fun pos =>
      ⟨fun name => slots[pos name]?.getD slots.size⟩
  ⟨resolve bound, by
    have same : bound.get.get = fun n => args[(q.args.map (·.name)).idxOf n]?.getD args.length := by
      funext n
      change args.toArray[q.args.findIdx (·.name == n)]?.getD args.toArray.size = _
      simp only [ordinal_eq,List.getElem?_toArray,List.size_toArray]
    funext slot
    rw [resolve,same]
    rfl⟩

end Vive.Core.Typing
