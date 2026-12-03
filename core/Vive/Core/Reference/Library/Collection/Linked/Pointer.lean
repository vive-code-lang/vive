-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Connect

/-! Both link-word addresses of a live node fit the backing array.
    An exterior sentinel may be passed to a connection without
    requiring storage for that endpoint. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Arena
variable {a : Arena}
structure Fits (a : Arena) (n : Link) : Prop where
  valid : Linked.valid n
  back : a.space n true
  front : a.space n false
theorem Fits.space (h : a.Fits n) (b : Bool) : a.space n b := by cases b <;> first | exact h.back | exact h.front
theorem At.fits (x : a.At p n q) : a.Fits n.id := ⟨x.valid,exists_link x.before,exists_link x.after⟩
theorem location (h : a.chain p xs q) (m : n ∈ ids xs) : a.Fits n := by
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
  exact (position h).fits
def endPoint (a : Arena) (n : Link) := n≠0 → a.Fits n
theorem headFits (h : a.chain p xs q) : a.endPoint (first xs) :=
  fun nz => location h (first_mem (fun e => nz (by rw [e]; rfl)))
theorem tailFits (h : a.chain p xs q) : a.endPoint (last xs) :=
  fun nz => location h (last_mem (fun e => nz (by rw [e]; rfl)))
@[simp] theorem link_count (a : Arena) (n b x) : (a.connectEnd n b x).links.size=a.links.size := by
  unfold connectEnd; split <;> first | exact sizes .. | split <;> rfl
theorem Fits.same {b : Arena} (h : a.Fits n) (len : b.links.size=a.links.size) : b.Fits n :=
  ⟨h.valid,by unfold Arena.space; rw [len]; exact h.back,by unfold Arena.space; rw [len]; exact h.front⟩
theorem endpoint_same {b : Arena} (h : a.endPoint n) (len : b.links.size=a.links.size) : b.endPoint n := fun nz => (h nz).same len
end Arena
end Linked

end Vive.Core.Reference.Library.Collection
