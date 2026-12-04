-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Lookup.Move
import Vive.Core.Reference.Library.Body

/-! Within a nonempty segment a lookup transfers the selected
    source loan. At a boundary it releases the row loan
    before seeking in the next segment. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Lookup

variable {s : Context} {u : Point} {p : Checked} {q : CheckedProc} {m : Bool} {x : Row}
local notation "go" => run p s.policy q s.mem
abbrev seg (r : Request) (p : Place) (vs : List Value) :=
  ∃ x : Row,r.rows.data[p.row]?=some (Dense.box x) ∧ vs=x.items.toList
theorem where_ {p : Place} (h : Segment r m p vs) :
    (p.gap=false ∧ seg r p vs) ∨ (p.gap=true ∧ m=true ∧ p.row≠0 ∧ vs=cells r.sep) := by
  cases h with
  | row hit _ => exact .inl ⟨rfl,_,hit,rfl⟩
  | gap j nz _ => exact .inr ⟨rfl,j,nz,rfl⟩
private theorem row_yes (b : Shape q m) (live : s.src.rows.data[u.row]?=some (Dense.box x)) (fit : u.row<2^64)
    (small : u.col<2^64) (h : x.items.toList[u.col]?=some y) :
    go (n+(if m then 4 else 3)) (pc m false) (s.work m u)=go n (finish m true) (s.work m u none (Value.reference y)) := by
  have a := resident (m:=m) live fit
  have i := item (s:=s) (m:=m) (x:=x) small
  simp only [h,Option.isSome_some,Option.isSome_none,Option.map] at i
  cases m
  · have trip := (step (p:=p) (n:=n+2) (b.site 4) a).trans ((step (b.site 5) i).trans (step (b.site 10) (release_ (m:=false) (s:=s) (u:=u) (x:=x))))
    exact trip
  · have trip := (step (p:=p) (n:=n+3) (b.site 5) a).trans ((step (b.site 6) i).trans ((step (b.site 7) (release_ (m:=true) (s:=s) (u:=u) (x:=x))).trans (jump (b.site 8))))
    exact trip
private theorem row_no (b : Shape q m) (live : s.src.rows.data[u.row]?=some (Dense.box x)) (fit : u.row<2^64)
    (small : u.col<2^64) (h : x.items.toList[u.col]?=none) :
    go (n+(if m then 7 else 6)) (pc m false) (s.work m u)=go n (pc m m) (s.work m (if m then u.nextGap else u.zero)) := by
  have a := resident (m:=m) live fit
  have i := item (s:=s) (m:=m) (x:=x) small
  simp only [h,Option.isSome_some,Option.isSome_none,Option.map] at i
  cases m
  · have trip : go (n+6) 4 (s.work false u)=go (n+3) 7 (s.work false u) :=
      (step (b.site 4) a).trans ((step (b.site 5) i).trans (step (b.site 6) (release_ (m:=false) (s:=s) (u:=u) (x:=x))))
    exact trip.trans ((step (b.site 7) (move (m:=false) (s:=s) (u:=u))).trans ((step (b.site 8) (col (m:=false) (s:=s) (u:=u))).trans (jump (b.site 9))))
  · have trip : go (n+7) 5 (s.work true u)=go (n+4) 10 (s.work true u) :=
      (step (b.site 5) a).trans ((step (b.site 6) i).trans (step (b.site 9) (release_ (m:=true) (s:=s) (u:=u) (x:=x))))
    change go (n+7) 5 (s.work true u)=go n 14 (s.work true u.nextGap)
    exact trip.trans ((step (b.site 10) (move (m:=true) (s:=s) (u:=u))).trans ((step (b.site 11) (col (m:=true) (s:=s) (u:=u))).trans ((step (b.site 12) reset).trans (step (b.site 13) openGap))))
private theorem gap_yes (b : Shape q true) (fit : u.off<2^64) (h : (cells s.src.sep)[u.off]?=some y) :
    go (n+1) 14 (s.work true u)=go n 17 (s.work true u none (Value.reference y)) := by
  have a := separator (s:=s) fit
  simp only [h,Option.isSome_some,Option.isSome_none,Option.map] at a
  exact step (b.site 14) a
private theorem gap_no (b : Shape q true) (fit : u.off<2^64) (h : (cells s.src.sep)[u.off]?=none) :
    go (n+3) 14 (s.work true u)=go n 5 (s.work true u.nextRow) := by
  have a := separator (s:=s) fit
  simp only [h,Option.isSome_some,Option.isSome_none,Option.map] at a
  exact (step (b.site 14) a).trans ((step (b.site 15) openRow).trans (jump (b.site 16)))
def at_ (m : Bool) (c : Cursor) := pc m c.place.gap
abbrev loan (c : Cursor) := c.head.map Value.reference
def land (s : Context) (m : Bool) (c : Cursor) := s.work m (s.point c)
theorem hit {c : Cursor} (b : Shape q m) (seg : Segment s.src m c.place c.here) (h : c.ready) :
    ∃ k,k≤4 ∧ go (n+k) (at_ m c) (land s m c)=go n (finish m true) (s.work m (s.point c) none (loan c)) := by
  have fit : (s.point c).row<2^64 := Nat.lt_trans seg.index s.src.rows.small
  have pos := Nat.lt_trans h seg.length
  have got : c.head=some c.here[c.pos] := getElem?_pos c.here c.pos h
  unfold loan; rw [got]
  rcases where_ seg with ⟨row,x,seen,vs⟩ | ⟨gap,j,nz,vs⟩
  · have col : (s.point c).col=c.pos := by simp [Context.point,Point.encode,Cursor.index,row]
    have item : x.items.toList[(s.point c).col]?=some c.here[c.pos] := by rw [col,←vs];exact got
    refine ⟨if m then 4 else 3,by cases m <;> decide,?_⟩
    rw [at_,row]; exact row_yes b seen fit (col.symm ▸ pos) item
  · subst m
    have off : (s.point c).off=c.pos := by simp [Context.point,Point.encode,Cursor.offset,gap]
    have item : (cells s.src.sep)[(s.point c).off]?=some c.here[c.pos] := by rw [off,←vs];exact got
    refine ⟨1,by decide,?_⟩
    rw [at_,gap]; exact gap_yes b (off.symm ▸ pos) item
theorem skip {c : Cursor} (b : Shape q m) (seg : Segment s.src m c.place c.here) (h : c.pos=c.here.length) :
    ∃ k,k≤7 ∧ go (n+k) (at_ m c) (land s m c)=go n (at_ m (c.further m)) (land s m (c.further m)) := by
  have fit : (s.point c).row<2^64 := Nat.lt_trans seg.index s.src.rows.small
  have pos : c.pos<2^64 := h.symm ▸ seg.length
  rcases where_ seg with ⟨row,x,seen,vs⟩ | ⟨gap,j,nz,vs⟩
  · have col : (s.point c).col=c.pos := by simp [Context.point,Point.encode,Cursor.index,row]
    have item : x.items.toList[(s.point c).col]?=none := by simp [col,h,vs]
    refine ⟨if m then 7 else 6,by cases m <;> decide,?_⟩
    unfold at_ land
    rw [row,row_no b seen fit (col.symm ▸ pos) item]
    cases m <;> simp [Context.work,Context.point,Point.encode,Cursor.row,Cursor.index,Cursor.offset,Point.zero,
      Point.bump,Point.nextGap,Point.reset,Point.flag,Cursor.further,Place.next,row]
  · subst m
    have off : (s.point c).off=c.pos := by simp [Context.point,Point.encode,Cursor.offset,gap]
    have item : (cells s.src.sep)[(s.point c).off]?=none := by simp [off,h,vs]
    refine ⟨3,by decide,?_⟩
    have trip := gap_no (p:=p) (n:=n) b (off.symm ▸ pos) item
    have eq : (s.point c).nextRow=s.point (c.further true) := by
      simp [Point.nextRow,Context.point,Point.encode,Cursor.further,Place.next,gap,Cursor.row,Cursor.offset,
        Cursor.index,h,vs,extent,nz]
    rw [eq] at trip
    simpa [land,at_,pc,Cursor.further,Place.next,gap] using trip
end Lookup
end Joining

end Vive.Core.Reference.Library.Collection
