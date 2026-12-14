-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Numbers
import ViveProofs.Renderer.Objects.Bulk.Fill
import ViveProofs.Renderer.Objects.Bulk.Traverse

namespace ViveProofs.Renderer.Objects.Bulk
open Vive Vive.C.Objects Vive.C.Objects.Bulk Machine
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

/-- Both the gate and a loop store see these bytes in the live seed slot.
    A staged aggregate copies the same bytes to a private slot. -/
structure FillPayload (p : Fill c g) (base : Bases) (s : Slots) (val : Core.Reference.Value) (buf : ByteArray) : Prop where
  image : ImageAt p.shape val buf
  seed : (env c.worker.vars s base).bytes g.src (Storage.named p.ty) = some buf
  stored : ∀ t : Slots, t[p.temp]? = s[p.src]? → (env c.worker.vars t base).bytes p.tmp (stage p.shape) = some buf
  copied : p.temp ≠ p.src → s[p.src]? = some (some (.inline buf)) ∧ buf.size = g.width

theorem fillPayload (cell : s[p.src]? = some (some d))
    (held : Core.Native.ObjectC.Machine.Holds as base mem
      ((stage p.shape).elim (.object p.shape) .number) val d) :
    ∃ buf, FillPayload p base s val buf := by
  cases shape : stage p.shape with
  | none =>
    simp only [shape,Option.elim_none] at held
    cases held with
    | packed size image =>
      refine ⟨_,⟨by omega,image.raw⟩,?_,?_,fun _ => ⟨cell,size.trans p.width⟩⟩
      · simp [p.storage,shape,Inputs.bytes,env,Machine.aggregate,Machine.get,p.sHome,cell]
      · intro t item
        simp [shape,Inputs.bytes,env,Machine.aggregate,Machine.get,p.tHome,item,cell]
  | some k =>
    have src : g.src = p.tmp := p.seed.resolve_left (by simp [shape])
    have slot : p.temp = p.src := by simpa [src,p.tHome] using p.sHome
    have kind : numeric c.worker.vars p.tmp = some (ctype k) := by simp [p.tKind,shape]
    simp only [shape,Option.elim_some] at held
    cases held with
    | number value normal =>
      rename_i bits
      have first := scalarRead p.tempDirect p.tHome kind (show s[p.temp]? = _ from slot ▸ cell)
      have incoming : Core.Native.ObjectC.Incoming (env c.worker.vars s base) p.tmp p.shape val := by
        simp only [Core.Native.ObjectC.Incoming,shape]
        exact ⟨_,bits,first,value,normal.bits⟩
      obtain ⟨buf,seed,image⟩ := incoming.materialized
      refine ⟨buf,image,by simpa [p.storage,src] using seed,?_,fun apart => False.elim (apart slot)⟩
      intro t item
      have last := scalarRead p.tempDirect p.tHome kind (item.trans cell)
      simp only [Bulk.load] at first last
      simpa only [shape,Inputs.bytes,env,last,first] using seed

private theorem fillTransfer (h : j.FillFits m) (width : j.width = g.width)
    (input : FillPayload p base s val buf) (accept : j.fillByte fold buf = some b) :
    Transfer p.toCounter j base p.temps s (j.fill m b) := by
  have write (k) (hit : k < j.count) (t : Slots) (pos : Progress p.toCounter j t (j.index k))
      (item : t[p.temp]? = s[p.src]?) :
      Path c base ⟨p.store,t,j.fill m b k⟩ ⟨p.inc,t,j.fill m b (k+1)⟩ := by
    have wr := step_fill (yes := p.inc) (g := ⟨⟨g.dst,Bulk.load g.index⟩,p.failWrite⟩)
      p.printable p.plain h hit (p.width.trans width.symm) (pos.index base) pos.output (input.stored t item) input.image accept
    apply walk p.write
    simp only [Block.eval,← p.width,wr,Option.map]
  rcases p.read with ⟨same,start⟩ | ⟨staged,read⟩
  · intro k t hit pos src len
    refine ⟨t,?_,pos,src,len,fun _ _ => rfl⟩
    rw [start]
    exact write k hit t pos (same ▸ src)
  · rw [Fill.temps,if_neg staged.1]
    apply Transfer.single staged
    intro k t hit pos src
    obtain ⟨source,size⟩ := input.copied staged.1
    have path := walkLocal read (snapshot (base := base) (m := j.fill m b k) (p := p) (src.trans source) size pos.temp)
    refine ⟨.inline buf,path.trans (write k hit _ (pos.read staged (.inline buf)) ?_)⟩
    simp [Array.set!_eq_setIfInBounds,pos.temp,source]

/-- The compiler may decline constant folding. If it accepts the fill,
    the scalar loop reaches the same memory and external slots. -/
theorem fillShortcut (p : Fill c g) (same : j.src = j.dst) (width : j.width = g.width)
    (pos : Progress p.toCounter j s j.first) (input : FillPayload p base s val buf)
    (fits : ∀ fold b, j.fillByte fold buf = some b → j.FillFits m) :
    Shortcut c g base p.temps s m := by
  have job := pos.fillJob (base := base) same width
  intro fold label
  simp only [Gate.enter,p.fill,Gate.fillEnter,input.seed,job,bind,Option.bind,pure]
  cases accept : j.fillByte fold buf with
  | none => exact .inl rfl
  | some b =>
    have h := fits fold b accept
    have body := fillTransfer h width input accept
    obtain ⟨t,path,eq⟩ := body.finish pos (fill_zero h) (fill_count h)
    exact .inr ⟨_,t,_,by simp [pos.assign],path,eq⟩

end ViveProofs.Renderer.Objects.Bulk
