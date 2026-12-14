-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Fill
import ViveProofs.Renderer.Objects.Bulk.Traverse

namespace ViveProofs.Renderer.Objects.Bulk
open Vive C.Objects C.Objects.Bulk Machine
open C.Scalar (Expr)
variable {p : Fixed c g} {j : Job} {s : Slots} {base : Bases} {m : Memory}

private theorem initEval {e : Expr} (ok : initializer e = some n) (get : C.Scalar.Lookup) :
    e.eval get = some n := by
  cases e <;> try contradiction
  case literal t k => simpa only [initializer,Expr.eval] using ok
  case cast ty expr =>
    cases hit : initializer expr with
    | none => simp [initializer,hit] at ok
    | some v => simpa [Expr.eval,initEval hit get,initializer,hit] using ok

private theorem ty (p : Fixed c g) : numeric c.worker.vars p.tmp = some (ctype p.kind) := by
  rw [p.tKind,p.output]
  rfl

private def payload (p : Fixed c g) := p.kind.assign p.seed
private def scalarItem (p : Fixed c g) := Machine.converted (ctype p.kind) p.value.val

private theorem staged (p : Fixed c g) (temp : p.temp < s.size) :
    (env c.worker.vars (s.set! p.temp (some (scalarItem p))) base).bytes p.tmp (some p.kind) = some (payload p) := by
  let t := s.set! p.temp (some (scalarItem p))
  have got : Machine.get c.worker.vars t p.tmp = some (scalarItem p) := by
    simp [Machine.get,t,p.tHome,Array.set!_eq_setIfInBounds,temp]
  have direct : lookup c.worker.vars t (.outer p.tmp) = scalar c.worker.vars t p.tmp := by
    have h := p.tempDirect
    generalize p.tmp = home at h ⊢
    cases home <;> first | rfl | contradiction
  change (env c.worker.vars t base).bytes _ _ = _
  simp only [Inputs.bytes,env,Expr.eval,direct,scalar,ty p,got,scalarItem,Machine.converted,
    contents,bind,Option.bind,Option.map,pure]
  exact congrArg some p.same

theorem fixedFits (accept : j.fitted) (target : Core.Native.ObjectC.Resident mem j.dst j.width) :
    j.FillFits mem.regions := by
  simp only [Job.fitted,C.Copying.fits,Bool.and_eq_true,decide_eq_true_eq] at accept
  have less := accept.1.1.1
  exact ⟨UInt64.lt_iff_toNat_lt.mpr less,extent target accept.1.1.2 less⟩

private theorem paintZero (h : j.FillFits m) : j.paint m buf 0 = m := by
  simp [Job.paint,Job.repeatedStores,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h.target.region]
  simp [getElem!_pos m j.dst.region h.target.region]

private theorem storeSize : (j.repeatedStores src dst k).size = dst.size := by
  induction k with
  | zero => rfl
  | succ _ ih => exact memcpy_size.trans ih

private theorem putItem (h : j.FillFits m) (width : j.width = g.width) (hit : k < j.count)
    (pos : Progress p.toCounter j s (j.index k))
    (read : (env c.worker.vars s base).bytes p.tmp (some p.kind) = some (payload p)) :
    object c.worker.vars s base (j.paint m (payload p) k)
      (.write p.tmp ⟨⟨g.dst,Bulk.load g.index⟩,p.failWrite⟩ g.width
        (Core.Native.ObjectC.stage p.shape) (Core.Native.ObjectC.block p.shape).moves p.inc) =
      some ⟨p.inc,s,j.paint m (payload p) (k+1)⟩ := by
  let buf := payload p
  let data := j.repeatedStores buf m[j.dst.region]! k
  let at_ := j.pos j.dst+k*j.width
  have stride : (j.dst.position (j.index k) g.width).toNat = at_ := by
    rw [←width,position h.target hit]
  have bound : at_ + g.width ≤ data.size := by
    simpa only [at_,data,storeSize,←width,Nat.succ_mul,Nat.add_assoc] using room h.target hit
  have inside : ¬j.index k ≥ j.dst.length := by
    have := UInt64.lt_iff_toNat_lt.mp (index_lt hit)
    have := UInt64.le_iff_toNat_le.mp h.target.limit
    rw [GE.ge,UInt64.le_iff_toNat_le]; omega
  have temp : (j.paint m buf k)[j.dst.region]? = some data := by
    simp [data,Job.paint,Array.set!_eq_setIfInBounds,h.target.region]
  have step : (Copies.whole g.width).exec buf data 0 at_ g.width = some (memcpy buf data 0 at_ g.width) := by
    have size : buf.size = g.width := p.size
    have fits : (Copies.whole g.width).fits id g.width := by simp [Script.fits,Script.run,Copies.whole,Position.eval]
    simp [Copies.exec,guard,size,bound,fits,Copies.whole_apply]
  have next : (j.paint m buf k).set! j.dst.region (memcpy buf data 0 at_ g.width) = j.paint m buf (k+1) := by
    simp [data,at_,Job.paint,Job.repeatedStores,←width,Array.set!_eq_setIfInBounds,Array.setIfInBounds,h.target.region]
  have view : (env c.worker.vars s base).descriptor g.dst = some j.dst := pos.output
  change object _ _ _ (j.paint m buf k) _ = some ⟨_,_,j.paint m buf (k+1)⟩
  change _ = some buf at read
  simp only [object,Command.exec,view,pos.index base,p.output,p.moves,read,C.Objects.write,if_neg inside,stride,
    temp,step,bind,pure,Option.bind,save,Machine.publish,Machine.install,next]

private theorem stagePath (p : Fixed c g) (temp : p.temp < s.size) :
    Path c base ⟨p.start,s,m⟩ ⟨p.store,s.set! p.temp (some (scalarItem p)),m⟩ := by
  apply walk p.assign
  simp [Block.eval,initEval p.eval,put,guard,ty p,Machine.set,p.tHome,temp,scalarItem]

private theorem fixedTransfer (h : j.FillFits m) (width : j.width = g.width) :
    Transfer p.toCounter j base [p.temp] s (j.paint m (payload p)) := by
  apply Transfer.single p.staged
  intro k t hit pos _
  have next := putItem h width hit (pos.read p.staged (scalarItem p)) (staged p (base := base) pos.temp)
  refine ⟨scalarItem p,(stagePath p pos.temp).trans ?_⟩
  apply walk p.write
  simp only [Block.eval,next,Option.map]

theorem fixedShortcut (p : Fixed c g) (same : j.src = j.dst) (width : j.width = g.width)
    (pos : Progress p.toCounter j s j.first) (fits : j.fitted → j.FillFits m) :
    Shortcut c g base [p.temp] s m := by
  have job := pos.fillJob (base := base) same width
  intro fold label
  simp only [Gate.enter,p.fill,Gate.fixedEnter,job,bind,Option.bind,pure]
  by_cases hit : j.fitted
  · have h := fits hit
    have body := fixedTransfer (base := base) (s := s) (p := p) h width
    obtain ⟨t,path,eq⟩ := body.finish pos (paintZero h) (fill_count h)
    exact .inr ⟨_,t,_,by simp [hit,pos.assign,payload],path,eq⟩
  · exact .inl (by simp [hit])

end ViveProofs.Renderer.Objects.Bulk
