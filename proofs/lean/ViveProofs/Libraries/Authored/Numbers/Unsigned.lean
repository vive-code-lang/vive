-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Trailing
import ViveProofs.Arithmetic.Conversion.Unsigned

/-! The result of converting binary64 to an unsigned word
    is optional. Both exits preserve the exact floating input
    encoding, including its sign and any NaN payload. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Unsigned
open Reference Reference.Library
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Conversion (unsignedResult unsigned_result argument)
open Arithmetic.Conversion.Scaling (packed)
abbrev Bits := Vive.IEEE.Raw .binary64
def spec (up : Bool) (r : Request Bits) : Adapter.Call :=
  let v := unsignedResult up r.input
  ⟨argument r.input,r.mem,r.policy,0,v.isSome,#[some (.fp .binary64 r.input),v.map packed],r.mem⟩
private theorem prefix_ {xs : Slots} (a : xs[0]? = some x) (b : xs[1]? = some y) : Prefix #[x,y] xs := by
  change xs.toList.take 2=[x,y]
  rw [←Array.getElem?_toList] at a b
  generalize xs.toList=l at *
  cases l
  · contradiction
  · rename_i s ls
    cases ls
    · contradiction
    · simp_all
def build (v : Implements q (unsigned up)) (t : Trailing.Tail q 1) : Adapter.Implementation (spec up) p q where
  cost := ⟨0+q.code.size,0⟩
  executes r := by
    let x := r.input
    obtain ⟨ok,out,ran,returned⟩ := unsigned_result (p:=p) (policy:=r.policy) (m:=r.mem) (extra:=0) v x
    have initial (i) (h : i<2) : (entrySlots q (argument x))[i]?=(argument x)[i]? := by
      rw [entrySlots,Array.getElem?_append_left (show i<(argument x).size from h)]
    have a : out[0]?=some (some (.fp .binary64 x)) :=
      (Trailing.saved t (i:=0) (by decide) (.inl (by decide)) ran).trans (initial 0 (by decide))
    change Returns p r.policy (0+q.code.size) _ _ (unsignedResult up x).isSome #[some (.fp .binary64 x),(unsignedResult up x).map packed] _
    cases eq : unsignedResult up x
    · rw [eq] at returned
      have no : ok=false := returned.1
      have b : out[1]?=some none := (Trailing.saved t (i:=1) (by decide) (.inr no) ran).trans (initial 1 (by decide))
      subst ok;exact ⟨out,ran,prefix_ a b⟩
    · rw [eq] at returned
      have yes : ok=true := returned.1
      have b := returned.2 yes
      rw [CallInventory.value_eq_join] at b
      subst ok;exact ⟨out,ran,prefix_ a (Option.join_eq_some.mp b)⟩
def read? (up) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec up) p q) := do
  if h : Trailing.Tail q 1 then
    let v ← (unsigned up).check? q
    return build v.down h
  none
end Numbers.Unsigned

end ViveProofs.Libraries.Authored
