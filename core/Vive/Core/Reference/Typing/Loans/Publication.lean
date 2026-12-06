-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Results

/-! Publishing a read either retains its immediate parents or
    rebases them to the named inputs of the declaration. In the
    second case, the typing rule supplies a path to those inputs. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
variable {g : Env} {before after : Slots} {i : Nat} {src : Roots}

def Retains (g : Env) (before after : Slots) (roots : List Nat) :=
  ∀ j ∈ roots, readType (g.ty j) → after[j]! = before[j]!

def KeptNames (g : Env) (before after : Slots) :=
  ∀ i, readType (g.ty i) → ∀ src, g.roots i = some src → Retains g before after src.roots

theorem Same.names {d : Proc} (h : Same d before after) (sig : Signature (g.withProc d)) :
    KeptNames (g.withProc d) before after := by
  intro i read src named j parent _
  rw [CallInventory.value_eq_join,CallInventory.value_eq_join,h j (lender sig read named parent).original]

theorem Kept.between (old : Kept d start f before) (next : Kept d start f' after) : Same d before after :=
  fun j arg => (next.same j arg).trans (old.same j arg).symm

theorem Supported.retains (h : Supported g after base roots) (hold : Retains g before after roots) :
    Supported g before base roots := h.transfer (fun j mem kind _ eq => (hold j mem kind).trans eq)

def Derived (g : Env) (before after : Slots) (roots : List Nat) (dst : Nat) :=
  ∀ base, Supported g before base roots → ∀ v, after[dst]! = some v → Projected base v

theorem Links.publish (h : Links g f before) (kept : KeptNames g before after)
    (retains : Retains g before after src.roots) (derived : Derived g before after src.roots i)
    (from_ : From g f i src) (roots : parents next i = ((g.roots i).getD src).roots) :
    Link g next after i := by
  intro kind _ value held base support
  apply derived base ?_ value held
  rw [roots] at support
  cases declared : g.roots i
  · rw [declared] at support
    exact support.retains retains
  · rename_i dst
    rw [declared] at support
    have scope := support.retains (kept i kind dst declared)
    intro j mem
    have path := from_ _ (Option.mem_toList.mpr declared) j mem
    rw [read_window kind] at path
    exact h.covered scope path

theorem issue_parents (kind : readType (g.ty i)) : (issued g i src).parents = ((g.roots i).getD src).roots := by
  simp [issued,read_window kind,SlotState.parents]

theorem write_parents (kind : readType (g.ty i)) (source_ : writeRoots g op i = some src) :
    (writeState g op i).parents = ((g.roots i).getD src).roots := by
  simp only [writeState,source_]
  repeat' first | exact issue_parents kind | split
  rename_i dst parent a n none_ opt offset hit
  cases Option.some.inj source_
  rw [Option.isNone_iff_eq_none.mp none_]
  rfl

end Vive.Core.Reference.Typed.Loans
