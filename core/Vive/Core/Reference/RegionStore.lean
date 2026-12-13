-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas
import Vive.Core.Reference.State

namespace Vive.Core.Reference
namespace OctetLifetime

/-- The two fields used by the temporary loan allocator. Interior
    vacancies are kept until the last occupied region above them ends. -/
abbrev Store := MProd (Array ByteArray) (Std.HashSet Nat)
@[inline] def store (m : Memory) : Store := ⟨m.regions,m.vacantRegions⟩

namespace Store

@[inline] def mark (s : Store) (r : Nat) : Store := ⟨s.fst.set! r ByteArray.empty,s.snd.insert r⟩

@[inline] def last (s : Store) := s.fst.size-1

@[inline] def shorten (s : Store) : Store := ⟨s.fst.pop,s.snd⟩

/-- Read the tail index first so the array pop can reuse its storage. -/
@[inline] def absorb (s : Store) : Store :=
  let i := s.last
  ⟨s.fst.pop,s.snd.erase i⟩

/-- Trailing vacancies are reclaimed without renumbering any live region. -/
def trim (s : Store) : Store :=
  if _hole : !s.snd.isEmpty && s.snd.contains s.last then trim s.absorb else s
termination_by s.snd.size
decreasing_by
  simp [Std.HashSet.isEmpty_eq_size_eq_zero] at _hole
  simp [absorb,Std.HashSet.size_erase,Std.HashSet.mem_iff_contains,_hole.2]
  omega

@[inline] def retire (s : Store) (i : Nat) : Store :=
  if i+1 == s.fst.size then s.shorten.trim else s.mark i

end Store
end OctetLifetime

@[inline] def reclaimRegion (m : Memory) (i : Nat) : Memory :=
  let s := (OctetLifetime.store m).retire i
  {m with regions := s.fst,vacantRegions := s.snd}

end Vive.Core.Reference
