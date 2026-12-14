-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Fill
import ViveProofs.Renderer.Objects.Bulk.Traverse

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
open Vive.Core.Native.ObjectC (ImageAt stage)
variable {p : Fill c g} {j : Job} {s : Slots} {base : Bases} {m : Memory} {buf : ByteArray}

private theorem entire (size : buf.size = w) :
    memcpy buf (buffer w (fun _ => 0)) 0 0 w = buf := by
  apply Vive.Core.Reference.ObjectCodec.bytesEqual
  intro i
  by_cases hit : i < w
  · simpa only [Nat.zero_add] using
      (memcpy_in (src := buf) (dst := buffer w (fun _ => 0)) (from_ := 0) (to_ := 0) hit
        (by simpa [size]) (by simpa))
  · rw [getElem?_neg, getElem?_neg]
    · change ¬i < buf.size
      simpa [size] using hit
    · change ¬i < (memcpy buf (buffer w (fun _ => 0)) 0 0 w).size
      simpa using hit

private theorem snapshot (source : s[p.src]? = some (some (.inline buf)))
    (size : buf.size = g.width) (temp : p.temp < s.size) :
    (Locals.Block.copy p.temp ⟨p.src,false,0,p.ty⟩ g.width none p.store).eval c.worker.vars s [] base m =
      some ⟨p.store,s.set! p.temp (some (.inline buf)),m⟩ := by
  simp [Locals.Block.eval,Locals.Source.locate,Locals.Source.owner,Machine.slot,source,size,guard,
    Locals.copy,Locals.copyAt,entire size,Locals.write,temp]

def FillReady (p : Fill c g) (f : Frame) :=
  ∃ j : Job, j.src = j.dst ∧ j.width = g.width ∧ Progress p.toCounter j f.slots j.first ∧
    ∃ val buf, f.slots[p.src]? = some (some (.inline buf)) ∧ buf.size = g.width ∧
      ImageAt p.shape val buf ∧ (∀ fold b, j.fillByte fold buf = some b → j.FillFits f.heap)

private theorem fillTransfer (h : j.FillFits m) (width : j.width = g.width)
    (source : s[p.src]? = some (some (.inline buf))) (size : buf.size = g.width)
    (image : ImageAt p.shape val buf) (accept : j.fillByte fold buf = some b) :
    Transfer p.toCounter j base p.temps s (j.fill m b) := by
  have write (k) (hit : k < j.count) (t : Slots) (pos : Progress p.toCounter j t (j.index k))
      (item : t[p.temp]? = some (some (.inline buf))) :
      Path c base ⟨p.store,t,j.fill m b k⟩ ⟨p.inc,t,j.fill m b (k+1)⟩ := by
    have bytes : (env c.worker.vars t base).bytes p.tmp (stage p.shape) = some buf := by
      simp [p.aggregate,Inputs.bytes,env,aggregate,Machine.get,p.tHome,item]
    have wr := step_fill (yes := p.inc) (g := ⟨⟨g.dst,Bulk.load g.index⟩,p.failWrite⟩)
      p.printable p.plain h hit (p.width.trans width.symm) (pos.index base) pos.output bytes image accept
    apply walk p.write
    simp only [Block.eval,← p.width,wr,Option.map]
  rcases p.read with ⟨same,start⟩ | ⟨staged,read⟩
  · intro k t hit pos src len
    refine ⟨t,?_,pos,src,len,fun _ _ => rfl⟩
    rw [start]
    exact write k hit t pos (same ▸ src.trans source)
  · rw [Fill.temps,if_neg staged.1]
    apply Transfer.single staged.1
    intro k t hit pos src
    have path := walkLocal read (snapshot (base := base) (m := j.fill m b k) (p := p) (src.trans source) size pos.temp)
    refine ⟨.inline buf,path.trans (write k hit _ (pos.read (.inline buf)) ?_)⟩
    simp [Array.set!_eq_setIfInBounds,pos.temp]

/-- The compiler may decline constant folding. If it accepts the fill,
    the scalar loop reaches the same memory and external slots. -/
theorem FillReady.shortcut (h : FillReady p f) : Shortcut c g base p.temps f.slots f.heap := by
  obtain ⟨j,same,width,pos,val,buf,source,size,image,fits⟩ := h
  have seed : (env c.worker.vars f.slots base).bytes g.src (Storage.named p.ty) = some buf := by
    simp [p.object_,Inputs.bytes,env,aggregate,Machine.get,p.sHome,source]
  have job := pos.fillJob (base := base) same width
  intro fold label
  simp only [Gate.enter,p.fill,Gate.fillEnter,seed,job,bind,Option.bind,pure]
  cases accept : j.fillByte fold buf with
  | none => exact .inl rfl
  | some b =>
    have h := fits fold b accept
    have body := fillTransfer (base := base) (p := p) h width source size image accept
    obtain ⟨t,path,eq⟩ := body.finish pos (fill_zero h) (fill_count h)
    exact .inr ⟨_,t,_,by simp [pos.assign],path,eq⟩

end ViveProofs.Renderer.Objects.Bulk
