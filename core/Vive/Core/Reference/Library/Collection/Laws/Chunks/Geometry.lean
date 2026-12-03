-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Chunks
import Vive.Core.Reference.Library.Collection.Laws.Rows

/-! A chunk cursor covers a contiguous interval of full chunks
    and at most one short chunk. Its count and pending short size
    determine exactly how many live elements remain. -/
namespace Vive.Core.Reference.Library.Collection

namespace Chunks
namespace Geometry
abbrev Bounds := Token Nat

def area (count width short : Nat) :=
  if short=0 then count*width else (count-1)*width+short
def takeShort (count : Nat) (back : Bool) := back || count==1
def picked (count width short : Nat) (back : Bool) := if takeShort count back && short != 0 then short else width
def residual (count short : Nat) (back : Bool) := if takeShort count back then 0 else short

theorem split (width short count : Nat) (valid : short < width) (live : 0<count) (back : Bool) :
    let n := area count width short
    let z := picked count width short back
    let rest := residual count short back
    0 < z ∧ z ≤ width ∧
      z = (if back && short != 0 then short else min n width) ∧
      z+area (count-1) width rest = n ∧ (rest≠0 → count>1) := by
  cases count with
  | zero => omega
  | succ n =>
    cases n <;> by_cases z : short=0 <;> cases back <;>
      simp [area,picked,residual,takeShort,z,Nat.succ_mul] <;> omega

def sign (back : Bool) : Nat := if back then 1 else 0
def remaining (t : Bounds) := t.stop-t.first
def pending (t : Bounds) (exact_ : Bool) := if exact_ then 0 else t.short
def start (g : Rows.Grid) (back exact_ : Bool) : Bounds :=
  let lo := if exact_ then g.begin back else 0
  let hi := if exact_ then g.begin back+g.area else g.total
  let n := g.count + (if exact_ || g.short==0 then 0 else 1)
  ⟨lo,hi,g.width,g.short,n,sign back⟩
def forward (t : Bounds) (back : Bool) := decide (t.reverse=sign back)
def restAt (total : Nat) (t : Bounds) := if t.reverse=0 then total-t.short else 0
def excludes (total : Nat) (t : Bounds) := if t.reverse=0 then t.stop+t.short≤total else t.short≤t.first

structure Valid (t : Bounds) (total : Nat) (exact_ : Bool) : Prop where
  order : t.first ≤ t.stop
  bound : t.stop ≤ total
  orientation : t.reverse ≤ 1
  short : t.short < t.size
  size : remaining t = area t.count t.size (pending t exact_)
  leftover : pending t exact_ ≠ 0 → t.count>0
  disjoint : exact_ → excludes total t

variable {t : Bounds} {g : Rows.Grid}
theorem created (pos : g.width>0) (back exact_ : Bool) : Valid (start g back exact_) g.total exact_ := by
  have short := g.shorter pos
  have eq := g.partition
  unfold Rows.Grid.area at eq
  cases exact_ <;> cases back <;> by_cases z : g.short=0 <;>
    constructor <;> simp [start,sign,remaining,pending,excludes,area,Rows.Grid.area,Rows.Grid.begin,z] <;> omega

def width (t : Bounds) (back exact_ : Bool) := picked t.count t.size (pending t exact_) back
def short (t : Bounds) (back exact_ : Bool) := if exact_ then t.short else residual t.count t.short back
def offset (t : Bounds) (back exact_ : Bool) := if forward t back then t.first else t.stop-width t back exact_
def after (t : Bounds) (back exact_ : Bool) :=
  let n := width t back exact_
  let u := if forward t back then {t with first:=t.first+n} else {t with stop:=t.stop-n}
  {u with short:=short t back exact_,count:=t.count-1}

theorem Valid.pending (h : Valid t total e) : Geometry.pending t e < t.size := by
  have := h.short; unfold Geometry.pending; split <;> omega
theorem Valid.interval (h : Valid t total e) (live : t.count>0) :
    0<width t back e ∧ width t back e≤t.size ∧ width t back e≤remaining t := by
  obtain ⟨pos,le,_,cover,_⟩ := split _ _ _ h.pending live back
  rw [←h.size] at cover
  exact ⟨pos,le,by unfold width; omega⟩
theorem Valid.computed (h : Valid t total e) (live : t.count>0) : width t back e =
    (if back && Geometry.pending t e != 0 then Geometry.pending t e else min (remaining t) t.size) := by
  rw [h.size]; exact (split _ _ _ h.pending live back).2.2.1
theorem nextPending (t : Bounds) (back e) :
    pending (after t back e) e=residual t.count (pending t e) back := by
  cases e <;> simp [pending,after,short,residual]
theorem Valid.shrinks (h : Valid t total e) (live : t.count>0) :
    remaining (after t back e) + width t back e = remaining t := by
  have o := h.order
  have le := (h.interval (back:=back) live).2.2
  unfold remaining at *
  unfold after
  split <;> dsimp only <;> omega
theorem Valid.advance (h : Valid t total e) (live : t.count>0) : Valid (after t back e) total e := by
  have o := h.order
  have b := h.bound
  have l := (h.interval (back:=back) live).2.2
  unfold remaining at l
  obtain ⟨_,_,_,cover,short_⟩ := split _ _ _ h.pending live back
  rw [←h.size] at cover
  change width t back e + _ = remaining t at cover
  have left := h.shrinks (back:=back) live
  have sz : (after t back e).size=t.size := by unfold after; split <;> rfl
  have count : (after t back e).count=t.count-1 := rfl
  constructor
  · unfold after; split <;> dsimp only <;> omega
  · unfold after; split <;> dsimp only <;> omega
  · unfold after; split <;> exact h.orientation
  · rw [sz]
    change Geometry.short t back e < t.size
    have old := h.short
    unfold Geometry.short residual; split <;> first | omega | (split <;> omega)
  · rw [sz,count,nextPending]; omega
  · rw [count,nextPending]; intro nz; have := short_ nz; omega
  · intro exact_
    have sep := h.disjoint exact_
    cases exact_
    unfold excludes at *
    unfold after
    split <;> simp [Geometry.short] <;> split at sep <;> simp_all <;> omega

theorem Valid.cover (h : Valid t total e) (live : t.count>0) :
    let i := offset t back e
    let n := width t back e
    let u := after t back e
    t.first ≤ i ∧ i+n ≤ t.stop ∧
      (if forward t back then i=t.first ∧ i+n=u.first ∧ u.stop=t.stop
       else u.first=t.first ∧ u.stop=i ∧ i+n=t.stop) := by
  have o := h.order
  have l := (h.interval (back:=back) live).2.2
  unfold remaining at l
  by_cases start : forward t back <;> simp [offset,after,start] <;> omega

theorem Valid.empty (h : Valid t total e) : t.count=0 ↔ t.first=t.stop := by
  have o := h.order
  constructor
  · intro z
    have p : Geometry.pending t e=0 := by apply Classical.byContradiction; intro nz; have := h.leftover nz; omega
    have n := h.size
    simp only [z,p,area,↓reduceIte,Nat.zero_mul,remaining] at n
    omega
  · intro eq
    apply Classical.byContradiction; intro live
    obtain ⟨pos,_,lt⟩ := h.interval (back:=false) (by omega)
    unfold remaining at lt; omega

end Geometry
end Chunks

end Vive.Core.Reference.Library.Collection
