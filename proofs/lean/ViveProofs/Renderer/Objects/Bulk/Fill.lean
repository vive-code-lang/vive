-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Assignment
import ViveProofs.Renderer.Objects.Bulk.Traverse

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Core.Native C.Objects C.Objects.Bulk Machine Core.Reference.ObjectCodec
variable {p : Counter c g} {j : Job} {s : Slots} {base : Bases} {m : Memory} {buf : ByteArray}

theorem fill_count (h : j.FillFits m) : j.index j.count = j.stop := by
  have := UInt64.lt_iff_toNat_lt.mp h.nonempty
  simp [Job.index,Job.count,show j.first.toNat+(j.stop.toNat-j.first.toNat) = j.stop.toNat by omega]

theorem fillFits (accept : j.active) (target : Core.Native.ObjectC.Resident mem j.dst j.width) :
    j.clipped.FillFits mem.regions := by
  have lt : j.clipped.first < j.clipped.stop := by
    unfold Job.clipped
    split
    · exact accept.1
    · exact accept.2
  have le : j.clipped.stop ≤ j.dst.length := by
    unfold Job.clipped
    split <;> simp_all
  exact ⟨lt,extent target (UInt64.le_iff_toNat_le.mp le) (UInt64.lt_iff_toNat_lt.mp lt)⟩

private theorem clipCount (j : Job) : j.clipped.count ≤ j.count := by
  simp only [Job.count,Job.clipped]
  split <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

abbrev stores (p : Counter c g) := (ObjectC.block p.shape).moves

theorem paintZero (h : j.FillFits m) : j.paint moves m buf 0 = m := by
  simp [Job.paint,Job.repeatedStores,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h.target.region]
  simp [getElem!_pos m j.dst.region h.target.region]

private theorem storeSize : (j.repeatedStores (stores p) src dst k).size = dst.size := by
  induction k with
  | zero => rfl
  | succ _ ih => exact (ObjectC.copies_size (mode := .scalars) (s := p.shape)).trans ih

theorem paintStep (h : j.FillFits m) (width : j.width = g.width) (hit : k < j.count)
    (size : p.shape.layout.size ≤ buf.size)
    (view : (env c.worker.vars s base).descriptor g.dst = some j.dst)
    (idx : (env c.worker.vars s base).word (Bulk.load g.index) = some (j.index k))
    (read : (env c.worker.vars s base).bytes p.tmp (ObjectC.stage p.shape) = some buf) :
    object c.worker.vars s base (j.paint (stores p) m buf k)
      (.write p.tmp ⟨⟨g.dst,Bulk.load g.index⟩,p.failWrite⟩ g.width
        (Core.Native.ObjectC.stage p.shape) (Core.Native.ObjectC.block p.shape).moves p.inc) =
      some ⟨p.inc,s,j.paint (stores p) m buf (k+1)⟩ := by
  let data := j.repeatedStores (stores p) buf m[j.dst.region]! k
  let at_ := j.pos j.dst+k*j.width
  have stride : (j.dst.position (j.index k) g.width).toNat = at_ := by
    rw [←width,position h.target hit]
  have bound : at_ + g.width ≤ data.size := by
    simpa only [at_,data,storeSize,←width,Nat.succ_mul,Nat.add_assoc] using room h.target hit
  have inside : ¬j.index k ≥ j.dst.length := by
    have := UInt64.lt_iff_toNat_lt.mp (index_lt hit)
    have := UInt64.le_iff_toNat_le.mp h.target.limit
    rw [GE.ge,UInt64.le_iff_toNat_le]; omega
  have temp : (j.paint (stores p) m buf k)[j.dst.region]? = some data := by
    simp [data,Job.paint,Array.set!_eq_setIfInBounds,h.target.region]
  have step : (ObjectC.block p.shape).moves.exec buf data 0 at_ g.width = some ((stores p).apply buf data 0 at_) := by
    rw [← p.width]
    exact ObjectC.copies_exec (mode := .scalars) p.printable.1 (by simpa using size) (p.width ▸ bound)
  have next : (j.paint (stores p) m buf k).set! j.dst.region ((stores p).apply buf data 0 at_) = j.paint (stores p) m buf (k+1) := by
    simp [data,at_,Job.paint,Job.repeatedStores,←width,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h.target.region]
  simp only [object,Command.exec,view,idx,read,C.Objects.write,if_neg inside,stride,
    temp,step,bind,pure,Option.bind,save,Machine.publish,Machine.install,next]

def supplied (p : Counter c g) (item : Option Datum) (s : Slots) :=
  item.elim s fun x => s.set! p.temp (some x)

private theorem Progress.supplied (pos : Progress p j s i) (valid : item.isSome → p.Staged) :
    Progress p j (supplied p item s) i := by
  cases item with
  | none => exact pos
  | some d => exact pos.read (valid rfl) d

private theorem suppliedSource (pos : Progress p j s i) (valid : item.isSome → p.Staged) :
    (supplied p item s)[p.src]? = s[p.src]? := by
  cases item with
  | none => rfl
  | some d => simp [supplied,Array.set!_eq_setIfInBounds,Array.setIfInBounds,pos.temp,(valid rfl).1]

private theorem suppliedAgain (pos : Progress p j s i) (item : Option Datum) :
    (supplied p item ((supplied p item s).set! p.cursor x)).set! p.cursor y =
    (supplied p item s).set! p.cursor y := by
  cases item <;> apply Array.ext_getElem? <;> intro k
  all_goals by_cases hit : k = p.cursor
  all_goals by_cases tmp : k = p.temp
  all_goals simp_all [supplied,Array.set!_eq_setIfInBounds,Array.setIfInBounds,pos.temp,pos.live,p.fresh.1,eq_comm]

def PaintSteps (p : Counter c g) (j : Job) (base : Bases) (s : Slots) (item : Option Datum) (heap : Nat → Memory) :=
  ∀ k t, k < j.clipped.count → Progress p j t (j.index k) → t[p.src]? = s[p.src]? →
    Path c base ⟨p.start,t,heap k⟩ ⟨p.inc,supplied p item t,heap (k+1)⟩

/-- A nonempty prefix ends at the checked latch with every slot in the
    same state, including any private copy of the last element. -/
private theorem PaintSteps.laps (body : PaintSteps p j base s item heap)
    (valid : item.isSome → p.Staged) (pos : Progress p j s j.first)
    (k : Nat) (hit : k < j.clipped.count) :
    Path c base ⟨g.header,s,heap 0⟩
      ⟨p.back,(supplied p item s).set! p.cursor (some (.number (j.index (k+1)))),heap (k+1)⟩ := by
  have step {label : String} {t : Slots} (k : Nat) (hit : k < j.clipped.count) (point : Reaches c (.atom (g.branch p.start)) label)
      (at_ : Progress p j t (j.index k)) (src : t[p.src]? = s[p.src]?) :
      Path c base ⟨label,t,heap k⟩
        ⟨p.back,(supplied p item t).set! p.cursor (some (.number (j.index (k+1)))),heap (k+1)⟩ := by
    have less := index_lt (Nat.lt_of_lt_of_le hit (clipCount j))
    have branch := walk (base := base) (m := heap k) point at_.branch
    rw [if_pos less] at branch
    rw [index_succ]
    exact Path.trans branch ((body k t hit at_ src).trans (walk p.advance ((at_.supplied valid).advance less)))
  induction k with
  | zero => exact step 0 hit (.here p.first) (by simpa only [index_zero] using pos) rfl
  | succ k prev =>
    have ready := pos.supplied valid
    have at_ := ready.next (j.index (k+1))
    have next := step (k+1) hit p.again at_ (by
      simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,ready.live,p.fresh.2.2.1,suppliedSource pos valid])
    rw [suppliedAgain pos] at next
    exact (prev (by omega)).trans next

theorem paintShortcut {q : Counter c g} (input : g.fill = some (q.paint seed))
    (read : seed.bytes c.worker.vars base s g.src = some buf)
    (ready : (q.paint seed).prepare c.worker.vars s g.src = some (supplied q item s))
    (valid : item.isSome → q.Staged)
    (same : j.src = j.dst) (width : j.width = g.width) (pos : Progress q j s j.first)
    (fits : j.active → j.clipped.FillFits m)
    (body : j.clipped.FillFits m → PaintSteps q j base s item (j.clipped.paint (stores q) m buf)) :
    Shortcut c g base temps s m := by
  have job := pos.fillJob (base := base) same width
  intro label
  left
  simp only [Gate.enter,input,Gate.fillEnter,job,bind,Option.bind,pure]
  by_cases hit : j.active
  · have h := fits hit
    have size : 0 < j.clipped.count := by
      have := UInt64.lt_iff_toNat_lt.mp h.nonempty
      unfold Job.count
      omega
    have path := (body h).laps valid pos (j.clipped.count-1) (by omega)
    have end_ : j.index j.clipped.count = j.clipped.stop := fill_count h
    rw [Nat.sub_add_cancel size,end_,paintZero h] at path
    have seedEq : (q.paint seed).seed = seed := rfl
    refine ⟨_,?_,path⟩
    simp only [if_pos hit,seedEq,read,ready,(pos.supplied valid).assign,bind,pure,Option.bind]
    rfl
  · by_cases more : j.first < j.stop
    · exact ⟨_,by simp [if_neg hit,more],0,rfl⟩
    · have path := walk (base := base) (m := m) (.here q.first) pos.branch
      rw [if_neg more] at path
      exact ⟨_,by simp [if_neg hit,more],path⟩

end ViveProofs.Renderer.Objects.Bulk
