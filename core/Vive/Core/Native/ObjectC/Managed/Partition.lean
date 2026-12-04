-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Pair
import Vive.Core.Native.ObjectC.Managed.Symbolic.Range

namespace Vive.Core.Native.ObjectC.Managed
open C.Objects.Managed (Tree Output)
open C.Service.Body (Definitions)
open Reference (Memory)
open C.Objects.Managed.Symbolic (inputEnv)

structure Upper (p : Checked) (q : CheckedProc) (defs : Definitions) (name : String) (m : Memory) (cut fuel : Nat) where
  native : C.Objects.Managed.Symbolic.Range defs name cut fuel
  same : Symbolic.program cut p q m fuel = native.results
  realizable : Realizable native.results

def Upper.get (c : Upper p q defs name m cut fuel) (x : UInt64) (h : cut ≤ x.toNat) :
    Agreement p q defs name [x] m fuel where
  initial := C.Objects.Managed.Symbolic.start (inputEnv x) c.native.initial
  entered := c.native.entered x
  results := c.native.results
  source := (Symbolic.runs x h (c.same.symm ▸ c.native.complete)).trans c.same
  native := c.native.runs h
  complete := c.native.complete
  possible := c.realizable

def upper (p : Checked) (q : CheckedProc) (defs : Definitions) (name : String) (m : Memory) (cut fuel : Nat) :
    Result (Upper p q defs name m cut fuel) := do
  let src := Symbolic.program cut p q m fuel
  if !src.complete then throw s!"no complete source execution above {cut}"
  let some native := C.Objects.Managed.Symbolic.inspect defs name cut fuel
    | throw s!"no complete C execution above {cut}"
  let results := native.results
  if ok : src = results ∧ Realizable results then return ⟨native,ok.1,ok.2⟩
  throw s!"different allocation outcomes above {cut}"

structure Partition (p : Checked) (q : CheckedProc) (defs : Definitions) (name : String) (m : Memory) (cut fuel : Nat) where
  large : Upper p q defs name m cut fuel
  small : (i : Fin cut) → Agreement p q defs name [i.val.toUInt64] m fuel

private def segment {α : Nat → Type} (evaluate : (i : Nat) → Result (α i)) : (n : Nat) → Result ((i : Fin n) → α i.val)
  | 0 => .ok fun i => i.elim0
  | n+1 => do
    let previous ← segment evaluate n
    let x ← evaluate n
    return fun ⟨i,h⟩ => if lo : i < n then previous ⟨i,lo⟩ else by
      have heq : i = n := by omega
      subst i
      exact x

def partition (p : Checked) (q : CheckedProc) (defs : Definitions) (name : String) (m : Memory) (cut fuel : Nat) :
    Result (Partition p q defs name m cut fuel) := do
  let high ← upper p q defs name m cut fuel
  let low ← segment (fun i => check p q defs name [i.toUInt64] m fuel) cut
  return ⟨high,low⟩

private def reindex (a : Agreement p q defs name [x] m fuel) (h : x = y) : Agreement p q defs name [y] m fuel :=
  {a with entered := h ▸ a.entered,source := h ▸ a.source}

def Partition.get (c : Partition p q defs name m cut fuel) (x : UInt64) : Agreement p q defs name [x] m fuel :=
  if h : x.toNat < cut then reindex (c.small ⟨x.toNat,h⟩) (by simp) else c.large.get x (by omega)

/-- A complete allocation tree for each individual index below the
    endpoint and a single tree for the entire remaining interval. -/
def Partition.trees (c : Partition p q defs name m cut fuel) : List (Tree Output) :=
  c.large.native.results :: List.ofFn (fun i => (c.small i).results)

theorem Partition.included (c : Partition p q defs name m cut fuel) (x : UInt64) : (c.get x).results ∈ c.trees := by
  unfold Partition.get Partition.trees
  split
  · rename_i lo
    apply List.mem_cons_of_mem
    exact List.mem_ofFn.mpr ⟨⟨x.toNat,lo⟩,rfl⟩
  · exact List.mem_cons_self

end Vive.Core.Native.ObjectC.Managed
