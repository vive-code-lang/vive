-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeLabel
import Vive.Core.IR.ProcInstance
import Vive.Core.Keys.Kind

namespace Vive.Core.KeyLower

/-- The shortest underscore extension outside the entry's namespace. -/
@[irreducible] def freshPrefix (entry : String) : String :=
  let stem := "__vive_"
  if entry.startsWith stem then
    let suffix := entry.toList.drop stem.length
    stem ++ String.mk ('_' :: suffix.takeWhile (· == '_'))
  else stem

/-- A specialized worker is named by its discovery index. -/
@[macro_inline] def instanceSymbol (entry : String) : Nat → String :=
  let stem := freshPrefix entry ++ "proc_"
  fun i => stem ++ toString i

/-- Keep the public root's name, including roots resembling generated symbols. -/
@[inline] def workerNames (entry : String) (all : List ProcInstance) : List (ProcInstance × String) :=
  let symbol := instanceSymbol entry
  all.mapIdx fun k i => (i, if i == ⟨entry,[]⟩ then entry else symbol k)

theorem workerNames_instances : (workerNames entry all).map Prod.fst = all := by
  apply List.ext_getElem <;> simp [workerNames]

theorem workerNames_root (member : (⟨root,[]⟩ : ProcInstance) ∈ all) :
    ((⟨root,[]⟩ : ProcInstance),root) ∈ workerNames root all := by
  obtain ⟨n,h,eq⟩ := List.mem_iff_getElem.mp member
  apply List.mem_iff_getElem.mpr
  refine ⟨n,by simpa [workerNames],?_⟩
  simp [workerNames,eq]

/-- An independent link of a caller reaches only a subset of the key types.
    Give the same operation on the same type the same name in either image. -/
def keySymbol (entry : String) : Keys.Kind → Ty → String :=
  let stem := freshPrefix entry
  fun kind t => stem ++ "key_" ++ Identifier.sequence [kind.name, Naming.typeLabel t]

def helperSymbol (entry : String) : String → String :=
  let stem := freshPrefix entry ++ "lib_"
  fun n => stem ++ n

end Vive.Core.KeyLower
