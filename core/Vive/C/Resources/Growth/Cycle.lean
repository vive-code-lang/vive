-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Growth.Results
import Vive.C.Resources.Container

namespace Vive.C.Resources.Growth
structure Completion where
  output : Option UInt64
  requested : Option Request
  freed : Option Allocation
  deriving DecidableEq, Repr

def summary (alloc : Reallocator) (n w : UInt64) : Completion :=
  let ans := plan alloc vacant n w
  if ans.published.isSome then ⟨some n,ans.request,some ⟨delivered alloc n w,n.toNat⟩⟩
  else ⟨none,ans.request,none⟩

abbrev Child := Call → Visit Unit Unit

/-- Read capacity only after initialization succeeds. The last
    operation invokes the container destructor named by the worker. -/
def cycle (header text symbol : String) (alloc : Reallocator) (n w : UInt64) (child : Child) : Option Completion := do
  let ans ← init header alloc n w
  match ans.published with
  | none => return ⟨none,ans.request,none⟩
  | some buf =>
    let count := buf.capacity.toUInt64
    let ⟨_,release,_,_⟩ ← Container.call text symbol header child buf []
    return ⟨some count,ans.request,some release⟩

/-- A completed capacity observation either refuses without releasing
    a pointer or releases exactly the newly constructed descriptor.
    The proof admits any destructor for the element type. -/
theorem complete (grow : checked header) (rt : Header.Checked header)
    (found : Container.Body.parse text = some ⟨symbol,.buffer,invoke⟩)
    (size : 0 < w.toNat) (child : Child) :
    cycle header text symbol alloc n w child = some (summary alloc n w) := by
  unfold cycle
  rw [initializes grow size]
  simp only [bind,Option.bind]
  cases h : (plan alloc vacant n w).published with
  | none => simp [summary,h]
  | some dst =>
    obtain rfl := created h
    have clean := Container.empty_buffer (ptr := delivered alloc n w) (cap := n.toNat) found rt child []
    simp [clean,summary,h]

end Vive.C.Resources.Growth
