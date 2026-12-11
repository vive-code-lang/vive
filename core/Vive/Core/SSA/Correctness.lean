-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Arguments
import Vive.Core.IR.Program
import Vive.Core.Reference.Operands

namespace Vive.Core.SSA

/-- Values in an activation agree with their assigned live-in homes. -/
def Site.Realizes (site : Site) (slots : Reference.Slots) (word : Value → Result UInt64) :=
  ∀ v i, site.homes.lookup v = some i → Reference.readArg slots (.reg i) = word v

def Word.read (slots : Reference.Slots) (word : Value → Result UInt64) : Word → Result UInt64
  | .literal n => .ok n
  | .use v => word v
  | .load p => Reference.readArg slots (.reg p.index)

/-- Equal values can share a read home, but forming an address always uses
    the original object's home. Another copy may be overwritten during the loan. -/
theorem Site.lowerBinding_address (site : Site) (binding : Binding) :
    site.lowerBinding .address binding = binding.home := by cases binding <;> rfl

/-- A lowered word read observes the same value as its SSA use. -/
theorem Site.lowerWord_read (site : Site) (slots : Reference.Slots) (values : Value → Result UInt64) (w : Word)
    (held : site.Realizes slots values)
    (assigned : ∀ v, w = .use v → ∃ i, site.homes.lookup v = some i) :
    Reference.readArg slots (site.lowerWord w) = w.read slots values := by
  cases w with
  | literal n => rfl
  | load p => rfl
  | use v =>
    obtain ⟨i,found⟩ := assigned v rfl
    simpa [Site.lowerWord, Site.homeOf, Word.read, found] using held v i found

/-- The reference machine and frame certificates fetch the allocation of
    exactly the SSA instruction at this source site. -/
theorem fetch (p : CheckedProc) (pc : Nat) :
    p.code[pc]? = p.graph.sites[pc]?.map Site.lower := by
  simp [CheckedProc.code, p.graph.frame_eq, Array.getElem?_map]

end Vive.Core.SSA
