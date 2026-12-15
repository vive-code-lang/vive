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
  simp [Locals.Block.eval,Locals.Source.locate,Locals.Source.owner,Backing.get?,Machine.slot,source,size,guard,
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
  copied : p.toCounter.snapshot p.ty → ∃ d, s[p.src]? = some (some d) ∧
    ∀ (t : Slots) (m : Memory), t[p.src]? = s[p.src]? → p.temp < t.size →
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
      · intro read
        refine ⟨_,cell,?_⟩
        intro t m same room
        simp only [Counter.snapshot,shape] at read
        exact walkLocal read (snapshot (p := p) (same.trans cell) (size.trans p.width) room)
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
      · intro read
        refine ⟨_,cell,?_⟩
        intro t m same room
        simp only [Counter.snapshot,shape] at read
        obtain ⟨e,source,step⟩ := read
        have evaluated := scalarEval source (scalarRead direct p.sHome typed (same.trans cell))
        apply walk step
        simp [Block.eval,evaluated,put,guard,kind,Machine.set,p.tHome,room,
          C.Scalar.converted,Machine.converted,castAgain,show Core.intWord _ = bits from normal]

theorem fillShortcut (p : Fill c g) (same : j.src = j.dst) (width : j.width = g.width)
    (pos : Progress p.toCounter j s j.first) (input : FillPayload p base s val buf)
    (fits : j.active → j.clipped.FillFits m) :
    Shortcut c g base [] s m := by
  let heap := j.clipped.paint (stores p.toCounter) m buf
  have write (h : j.clipped.FillFits m) (k) (hit : k < j.clipped.count) (t : Slots)
      (now : Progress p.toCounter j t (j.index k)) (item : t[p.temp]? = s[p.src]?) :
      Path c base ⟨p.store,t,heap k⟩ ⟨p.inc,t,heap (k+1)⟩ := by
    have wr := paintStep (p := p.toCounter) h width hit input.image.1 now.output (now.index base) (input.stored t item)
    apply walk p.write
    simp only [heap,Block.eval,wr,Option.map]
  rcases p.read with ⟨direct,start⟩ | ⟨staged,read⟩
  · have ready : (p.toCounter.paint (.slot p.ty)).prepare c.worker.vars s g.src =
        some (supplied p.toCounter none s) := by simp [Paint.prepare,guard,Counter.paint,direct,supplied]
    apply paintShortcut p.fill input.seed ready (by simp) same width pos fits
    intro h k t hit now src
    rw [start]
    exact write h k hit t now (direct ▸ src)
  · obtain ⟨item,source,transfer⟩ := input.copied read
    have ready : (p.toCounter.paint (.slot p.ty)).prepare c.worker.vars s g.src =
        some (supplied p.toCounter (some item) s) := by
      simp [Paint.prepare,guard,Counter.paint,staged.1,Machine.get,p.sHome,source,Machine.set,p.tHome,pos.temp,supplied]
    apply paintShortcut p.fill input.seed ready (fun _ => staged) same width pos fits
    intro h k t hit now src
    apply (transfer t (heap k) src now.temp).trans
    exact write h k hit _ (now.read staged item) (by simp [Array.set!_eq_setIfInBounds,now.temp,source])

end ViveProofs.Renderer.Objects.Bulk
