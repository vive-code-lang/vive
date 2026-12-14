-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Resize.Grow
import Vive.Core.Reference.Library.BufferRepeat.Resize.Reserve
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply
import Vive.Core.Reference.Library.Collection.Dense.Preflight

/-! Resize paths distinguish shortening, unchanged length and growth.
    The exact and geometric policies share truncation and copied seeds. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Resize
open Adapter Collection.Dense.Preflight Compaction

variable {w : Bool}

theorem sameSize (e : Bool) (r : Request w) (same : r.stop.toNat = r.live.size) :
    resize e r = ⟨input r,r.mem,r.policy,0,true,input r,r.mem⟩ := by
  simp [resize,same,grow,ticket,capacity,Reference.request,r.valid,added,extended,input]

private inductive Mark where | length | target | seed | count deriving DecidableEq
private inductive Role where | original | seed | reserved | shorter | longer deriving DecidableEq
private abbrev Cell := Payload Mark Role
private abbrev Frame := Template Mark Cell
private def atoms (e : Bool) (r : Request w) : Env Mark Role where
  scalar
    | .length => r.live.size.toUInt64
    | .target => r.stop
    | .seed => match r.value with | .word v => v | _ => 0
    | .count => (added r).toUInt64
  object
    | .original => .buffer r.cap r.live
    | .seed => r.value
    | .reserved => .buffer (capacity e r) r.live
    | .shorter => .buffer r.cap (Truncate.kept r.live r.stop)
    | .longer => .buffer (capacity e r) (extended r)
  policy := r.policy
  memory i := if i=0 then r.mem else (resize e r).final
  units := (resize e r).units

private def values (e : Bool) (r : Request w) := (atoms e r).structured

private def label (e : Bool) (r : Request w) := Label.mk (position r.stop.toNat r.live.size) (ticket e r).1
private abbrev Input (w e : Bool) := Sample (label (w:=w) e)
private def env (x : Input w e b) := values e x.val
private def pair (v : Role) (n : Mark) : Frame := #[.object (.atom v),.word (.ref n)]
private def full (w : Bool) (v : Role) := (pair v .target).push (if w then .word (.ref .seed) else .object (.atom .seed))
private theorem seeded (r : Request w) (v) :
    (values e r).slots (full w v) = #[some ((values e r).object (.atom v)),word r.stop,some r.value] := by
  cases w
  · rfl
  · obtain ⟨n,h⟩ := r.seed rfl
    simp only [full,values,atoms,h];rfl

private def pattern (w : Bool) (b : Label) : Pattern Mark Cell :=
  let before := full w .original
  match b.order with
  | .eq => ⟨before,true,before,0⟩
  | .lt => ⟨before,true,full w .shorter,1⟩
  | .gt => ⟨before,b.ok,full w (if b.ok then .longer else .original),1⟩

private theorem meaning (r : Request w) : (pattern w (label e r)).eval (values e r) = resize e r := by
  rcases Nat.lt_trichotomy r.stop.toNat r.live.size with small | same | big
  · simp only [pattern,label,position,small,↓reduceIte,Pattern.eval,seeded]
    simp only [values,atoms,resize,small,↓reduceIte];rfl
  · simp only [pattern,label,position,same,Nat.lt_irrefl,↓reduceIte,Pattern.eval,seeded]
    simp only [values,atoms,sameSize e r same];rfl
  · simp only [pattern,label,position,Nat.not_lt.mpr (Nat.le_of_lt big),Nat.ne_of_gt big,↓reduceIte,Pattern.eval,seeded]
    simp only [values,atoms,resize,Nat.not_lt.mpr (Nat.le_of_lt big),↓reduceIte,grow]
    by_cases h : (ticket e r).1 <;> simp only [h,↓reduceIte] <;> rfl

private theorem order (x : Input w e b) : position x.val.stop.toNat x.val.live.size = b.order :=
  congrArg Label.order x.property
private theorem awarded (x : Input w e b) : (ticket e x.val).1 = b.ok :=
  congrArg Label.ok x.property
private theorem shorten (x : Input w e b) (small : b.order=.lt) : x.val.stop.toNat < x.val.live.size :=
  earlier.mp ((order x).trans small)
private theorem large (x : Input w e b) (big : b.order=.gt) : x.val.live.size ≤ x.val.stop.toNat :=
  Nat.le_of_lt (past.mp ((order x).trans big))

private def truncate (g : Truncate.Certificate q) (small : b.order=.lt) :
    Summary (env (w:=w) (e:=e) (b:=b)) p (entry env q (pair .original .target)) 0 :=
  ⟨true,pair .shorter .target,1,⟨4,3⟩,false,fun x => by
    let r := x.val
    have run := Truncate.Certificate.truncate (p:=p) (policy:=r.policy) (m:=r.mem) g r.cap r.live r.stop
    change Returns _ _ (4+3*(resize e r).units) _ _ _ _ (resize e r).final
    rw [resize,if_pos (shorten x small)]
    simp only [List.length_drop,Array.length_toList]
    rw [Nat.add_comm]
    exact run,by intro z;contradiction⟩

private def prepare (g : Implementation Reserve p q) (big : b.order=.gt) :
    Summary (env (w:=w) (e:=false) (b:=b)) p (entry env q (pair .original .count)) 0 :=
  ⟨b.ok,pair (if b.ok then .reserved else .original) .count,1,⟨g.cost.fixed,0⟩,false,fun x => by
    let r := x.val
    have fit := large x big
    have award : ticket false r = (b.ok,(ticket false r).2) := by rw [←awarded x]
    have run := reserved g r fit award
    change Returns _ _ (g.cost.fixed+0*_) _ _ _ _ (resize false r).final
    rw [resize,if_neg (Nat.not_lt.mpr fit)]
    simp only [Nat.zero_mul,Nat.add_zero,grow]
    by_cases h : b.ok <;> simp only [h,↓reduceIte] at run ⊢ <;> exact run,by intro z;contradiction⟩

private def refill (g : Fill.Worker q w) (big : b.order=.gt) (yes : b.ok) :
    Summary (env (w:=w) (e:=false) (b:=b)) p (entry env q (full w .reserved)) 1 :=
  ⟨true,full w .longer,1,⟨5,5⟩,false,fun x => by
    let r := x.val
    have ok : (ticket false r).1 := (awarded x).trans yes
    obtain ⟨kept,room,fit⟩ := bounds false r
    have run := Fill.Worker.fills (p:=p) (policy:=r.policy) (m:=(resize false r).final) g r.seed fit
      (Nat.le_trans r.valid kept) room
    change Returns _ _ (5+5*(resize false r).units)
      (Machine.frame q ((values false r).slots (full w .reserved))) _ _
      ((values false r).slots (full w .longer)) _
    have count : (resize false r).units = added r := by
      rw [resize,if_neg (Nat.not_lt.mpr (large x big))]
      simp only [grow,ok,↓reduceIte]
    rw [seeded,seeded,count,Nat.add_comm]
    exact run,by intro z;contradiction⟩

private def exactGrow (d : Implementation (grow (w:=w) true) p q) (big : b.order≠.lt) :
    Summary (env (w:=w) (e:=true) (b:=b)) p (entry env q (pattern w b).args) 0 :=
  ⟨(pattern w b).ok,(pattern w b).out,(pattern w b).final,d.cost,false,fun x => by
    have notSmall : ¬x.val.stop.toNat < x.val.live.size := by
      intro small
      exact big (by rw [←order x]; simp [position,small])
    have match_ : (pattern w b).eval (env x) = grow true x.val := by
      change (pattern w b).eval (values true x.val) = _
      have eq := congrArg (fun l => (pattern w l).eval (values true x.val)) x.property
      exact (eq.symm.trans (meaning x.val)).trans (if_neg notSmall)
    have run := d.executes x.val
    rw [←match_] at run
    exact run,by intro z;contradiction⟩

private def growth [DecidableEq Instr] (w : Bool) (p : Checked) (b : Label) (e : Bool) :
    Summarize (env (w:=w) (e:=e) (b:=b)) p :=
  match e with
  | false => fun q f m => do
    if h : b.order=.gt ∧ f=pair .original .count ∧ m=0 then
      let g ← provider? p q
      return h.2.1 ▸ h.2.2 ▸ prepare g h.1
    if h : b.order=.gt ∧ b.ok ∧ f=full w .reserved ∧ m=1 then
      let g ← Fill.worker? w q
      return h.2.2.1 ▸ h.2.2.2 ▸ refill g.down h.1 h.2.1
    none
  | true => fun q f m => do
    if h : b.order≠.lt ∧ f=(pattern w b).args ∧ m=0 then
      let d ← grow? w p q
      return h.2.1 ▸ h.2.2 ▸ exactGrow d h.1
    none

private def compose [DecidableEq Instr] (w e : Bool) (p : Checked) (b : Label) :
    Reader (env (w:=w) (e:=e) (b:=b)) p where
  primitive := structured? (fun x : Input w e b => atoms e x.val)
  calculate op left right := match op,left,right with
    | .sub,.ref .target,.ref .length =>
      if h : b.order=.gt then some ⟨.ref .count,fun x => (difference x.val (large x h)).symm⟩ else none
    | _,_,_ => none
  worker q f m := do
    if h : b.order=.lt ∧ f=pair .original .target ∧ m=0 then
      let g ← Truncate.read? q
      return h.2.1 ▸ h.2.2 ▸ truncate g.down h.1
    growth w p b e q f m

private def paths [DecidableEq Instr] (w e : Bool) (p : Checked) :
    Cases (resize (w:=w) e) Label Mark Cell p where
  all := all
  covers := covers
  classify := label e
  world _ := env
  pattern := pattern w
  meaning b x := by rcases x with ⟨r,rfl⟩;exact meaning r
  reader b := observe (compose w e p b) (.atom .original) (.ref .target) .length b.order
    (fun x => ⟨x.val.cap,x.val.live,rfl,rfl⟩)
    (by
      intro x
      change position x.val.stop.toNat x.val.live.size.toUInt64.toNat = _
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt x.val.valid x.val.fit)]
      exact order x)

def resize? [DecidableEq Instr] (w e : Bool) (p : Checked) (q : CheckedProc) :=
  (paths w e p).certify? q

def tagged? [DecidableEq Instr] (w e : Bool) (format : Collection.Dense.Edit.Format) (p : Checked) (q : CheckedProc) :=
  format.read? (flow:=.status) (paths w e p) (fun _ _ => ⟨_,rfl⟩) q

end Vive.Core.Reference.Library.BufferRepeat.Resize
