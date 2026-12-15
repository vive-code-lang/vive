-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Parent

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)
variable {w u v : Indices} {r s : Row} {t : Part}

/-- Compose one balancing step with a recursive erasure. The
    shifted child base translates the result to its original rank. -/
theorem Prepare.Descent.ascend (x : Prepare.Descent w u a h r s i j f g added)
    (original : Block w a (h+1) r) (nd : (r.part a).pages.Nodup)
    (child : Reduced u v (h+1) (s.child j) t g head fresh) :
    ∃ p : Part, Reduced w v (h+2) (r.part a) p f head (fresh++added) ∧
      (t.slots=(s.child j).slots → p.slots=r.slots) ∧
      (∀ k slot, Removed (s.child j).slots t.slots k slot → Removed r.slots p.slots (s.start j+k) slot) := by
  obtain ⟨c,eq,pos⟩ := Window.select s x.link
  let target := s.child j
  have src : s=c.wrap (.one target) := eq
  have index : s.start j=c.left.prev.length := by
    rw [src,←pos]
    exact (Prepare.single c target).2.1
  have block := x.block
  have distinct := x.custody.unique nd
  rw [src] at block distinct
  obtain ⟨branch,edit⟩ := c.reattach block distinct child x.ready
  let row := c.wrap (.one t)
  have count : row.count=s.count := by simp [row,src,Row.count]
  have bound : w.map a ≤ v.map a+1 := by
    have width : v.map a=row.count := branch.hdr.count
    have := original.hdr.count
    have := x.count
    omega
  rw [←src] at edit
  have ledger := x.custody.trans edit nd
  refine ⟨row.part a,⟨branch.live,rfl,bound,ledger⟩,?_,?_⟩
  · intro keep
    change t.slots=target.slots at keep
    change row.slots=r.slots
    rw [←x.order,src]
    simp only [row,Window.slots,Row.slots,keep]
  intro k slot gone
  change Removed target.slots t.slots k slot at gone
  change Removed r.slots row.slots (s.start j+k) slot
  rw [index,←x.order,src]
  exact c.removed gone

end ViveProofs.Libraries.BTree.Pages
