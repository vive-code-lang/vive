-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Numbers
import ViveProofs.Renderer.Values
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

open C.Scalar (CType Expr)

private theorem castAgain (t : CType) (v : Int) : t.convert (t.convert v) = t.convert v :=
  convert_id (convert_range t v)

private theorem scalarEval {e : Expr} (same : scalarSource ty e = some place)
    (got : (load place).eval vars = some (C.Scalar.converted ty n)) :
    e.eval vars = some (C.Scalar.converted ty n) := by
  cases e <;> try contradiction
  case load loc =>
    cases loc <;> try contradiction
    cases Option.some.inj same
    exact got
  case cast k inner =>
    simp only [scalarSource] at same
    split at same
    · rename_i match_
      cases eq_of_beq match_
      simp [Expr.eval,scalarEval same got,C.Scalar.converted,castAgain]
    · contradiction

/-- Both the gate and a loop store see these bytes in the live seed slot.
    Staging copies the seed into a private slot. -/
structure FillPayload (p : Fill c g) (base : Bases) (s : Slots) (val : Core.Reference.Value) (buf : ByteArray) : Prop where
  image : ImageAt p.shape val buf
  seed : (env c.worker.vars s base).bytes g.src (Storage.named p.ty) = some buf
  stored : ∀ t : Slots, t[p.temp]? = s[p.src]? → (env c.worker.vars t base).bytes p.tmp (stage p.shape) = some buf
  copied : p.toCounter.snapshot p.ty → ∀ (t : Slots) (m : Memory),
    t[p.src]? = s[p.src]? → p.temp < t.size → ∃ d, s[p.src]? = some (some d) ∧
      Path c base ⟨p.start,t,m⟩ ⟨p.store,t.set! p.temp (some d),m⟩

theorem fillPayload (cell : s[p.src]? = some (some d))
    (held : Core.Native.ObjectC.Machine.Holds as base mem
      ((stage p.shape).elim (.object p.shape) .number) val d) :
    ∃ buf, FillPayload p base s val buf := by
  cases shape : stage p.shape with
  | none =>
    simp only [shape,Option.elim_none] at held
    cases held with
    | packed size image =>
      refine ⟨_,⟨by omega,image.raw⟩,?_,?_,?_⟩
      · simp [p.storage,shape,Inputs.bytes,env,Machine.aggregate,Machine.get,p.sHome,cell]
      · intro t item
        simp [shape,Inputs.bytes,env,Machine.aggregate,Machine.get,p.tHome,item,cell]
      · intro read t m same room
        simp only [Counter.snapshot,shape] at read
        exact ⟨_,cell,walkLocal read (snapshot (p := p) (same.trans cell) (size.trans p.width) room)⟩
  | some k =>
    obtain ⟨direct,typed⟩ := p.seed.resolve_left (by simp [shape])
    simp only [shape,Option.map_some] at typed
    have kind : numeric c.worker.vars p.tmp = some (ctype k) := by simp [p.tKind,shape]
    simp only [shape,Option.elim_some] at held
    cases held with
    | number value normal =>
      rename_i bits
      have first := scalarRead direct p.sHome typed cell
      have incoming : Core.Native.ObjectC.Incoming (env c.worker.vars s base) g.src p.shape val := by
        simp only [Core.Native.ObjectC.Incoming,shape]
        exact ⟨_,bits,first,value,normal.bits⟩
      obtain ⟨buf,seed,image⟩ := incoming.materialized
      refine ⟨buf,image,by simpa [p.storage] using seed,?_,?_⟩
      · intro t item
        have last := scalarRead p.tempDirect p.tHome kind (item.trans cell)
        simp only [Bulk.load] at first last
        simpa only [shape,Inputs.bytes,env,last,first] using seed
      · intro read t m same room
        simp only [Counter.snapshot,shape] at read
        obtain ⟨e,source,step⟩ := read
        have evaluated := scalarEval source (scalarRead direct p.sHome typed (same.trans cell))
        refine ⟨_,cell,walk step ?_⟩
        simp [Block.eval,evaluated,put,guard,kind,Machine.set,p.tHome,room,
          C.Scalar.converted,Machine.converted,castAgain,show Core.intWord _ = bits from normal]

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
    obtain ⟨item,source,path⟩ := input.copied read t (j.fill m b k) src pos.temp
    refine ⟨item,path.trans (write k hit _ (pos.read staged item) ?_)⟩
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
