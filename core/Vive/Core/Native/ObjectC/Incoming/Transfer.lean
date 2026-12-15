-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Incoming.Rule
import Vive.C.Objects.Incoming.Steps

namespace Vive.Core.Native.ObjectC.Incoming
open Reference Reference.ObjectCodec
open C.Objects.Incoming (localStep)
open C.Objects.Locals (Block)
open C.Objects.Arrays (Elements)
open Machine (Scope Cells)
variable {ctx : Scope} {e : Elements} {s : Slots} {c : Cells}

def Follows (ctx : Scope) (p : Interleaving.Addresses) (base : C.Objects.Machine.Bases) (m : Memory) (c : Cells)
    (b : Block) (out : Effect) (yes no : String) :=
  ∃ vals, out.mem = m ∧ localStep ctx.vars base c m.regions b = some ⟨if out.ok then yes else no,vals,m.regions⟩ ∧
    State ctx p base m out.slots vals

theorem opening {count : Arg} (st : State ctx p base m s c) (shape : ElementsOf reg ctx e t)
    (dst_ : ctx.kind dst = .incoming t false) (fst : ctx.words.arg i = some x) (snd : ctx.words.arg count = some a)
    (ran : runOp policy s m (.openSlice dst e.source.slot i count) = .ok out) :
    Follows ctx p base m c (.sequence (.window dst e x a y n)) out y n := by
  obtain ⟨_,live,_⟩ := Result.bind_ok ran
  obtain ⟨d,cells,source,read,view⟩ := Ready.range st.ready shape.type_ live
  obtain ⟨first,len,had,got⟩ := Arrays.openReads source live ran
  have i_ := Machine.Eval.word (base := base) (st.store.arg had fst)
  have n_ := Machine.Eval.word (base := base) (st.store.arg got snd)
  rw [Arrays.openSlice source live had got] at ran
  cases hit : Span.project cells first.toNat len.toNat
  case none =>
    have missed : d.length.toNat < first.toNat+len.toNat := by
      rw [view.length]
      unfold Span.project at hit
      split at hit <;> first | contradiction | omega
    rw [hit] at ran
    cases ran
    exact ⟨c,rfl,by simp [C.Objects.Incoming.window_step shape.descriptor read i_ n_,window,missed,Arrays.window],st⟩
  case some xs =>
    obtain ⟨v,ok,rng⟩ := view.window hit
    rw [hit] at ran
    cases ran
    refine ⟨_,rfl,?_,st.set dst_ rng⟩
    simp [C.Objects.Incoming.window_step shape.descriptor read i_ n_,shape.width,ok,Arrays.window,C.Objects.Locals.write,
      st.store.size,Machine.Scope.named dst_]

theorem selecting (st : State ctx p base m s c) (shape : ElementsOf reg ctx e t)
    (dst_ : ctx.kind dst = .incoming t true) (arg : ctx.words.arg idx = some x)
    (ran : runOp policy s m (.borrowCell dst e.source.slot idx) = .ok out) (checked : edge = some n ∨ out.ok) :
    Follows ctx p base m c (.sequence (.item dst e x y edge)) out y n := by
  obtain ⟨j,got,tail⟩ := Result.bind_ok ran
  obtain ⟨_,live,_⟩ := Result.bind_ok tail
  obtain ⟨d,cells,source,read,view⟩ := Ready.range st.ready shape.type_ live
  have pos := Machine.Eval.word (base := base) (st.store.arg got arg)
  rw [Arrays.select source live got] at ran
  by_cases hit : j < d.length
  · have in_ := UInt64.lt_iff_toNat_lt.mp hit
    rw [view.length] at in_
    obtain ⟨v,idx_,item⟩ := (view.range (by omega)).item hit
    rw [idx_] at ran
    cases ran
    refine ⟨_,rfl,?_,st.set dst_ (.item item)⟩
    simp [C.Objects.Incoming.item_step shape.descriptor read pos,hit,Arrays.occurrence,shape.width,C.Objects.Locals.write,
      st.store.size,Machine.Scope.named dst_]
  · rw [getElem?_neg cells j.toNat (by rw [←view.length,←UInt64.lt_iff_toNat_lt]; exact hit)] at ran
    cases ran
    rw [checked.resolve_right (by simp [Arrays.occurrence])]
    exact ⟨c,rfl,by simp [C.Objects.Incoming.item_step shape.descriptor read pos,hit,Arrays.occurrence],st⟩

theorem Item.load (leaf : Item p base m d t v) (path : Path t fields a k) :
    ∃ x u, readFields v fields = .ok x ∧ C.Objects.Incoming.load m.regions d k a.layout.size (stage a) = some u ∧
      Machine.Holds req base m (Locals.target a) x u := by
  obtain ⟨x,pick,form⟩ := path.load leaf.packed
  obtain ⟨align,limit⟩ := path.form leaf.origin.aligned
  have extent := leaf.origin.live.resident.bound
  simp [leaf.one] at extent
  have usable : d.start.toNat+k+a.layout.size ≤ m.regions[d.region]!.size := by omega
  let ptr := C.Objects.Machine.Loan.mk d.region (d.start.toNat+k) (.inline m.regions[d.region]!) 0 1
  refine ⟨x,_,pick,?_,Locals.materialize (p := ptr) form align usable⟩
  simp [C.Objects.Incoming.load,leaf.origin.live.resident.region,guard,usable,ptr,C.Objects.Locals.copy]

private theorem scalar {place : PlacePath} (seen : readPlace s src place = .ok v) :
    runOp policy s m (.scalar dst (.project src place)) = .ok ⟨true,s.set! dst (some v),m⟩ := by
  simp [runOp,scalarResult,seen,bind,Except.bind,pure,Except.pure]

theorem transfer (st : State ctx p base m s c) (rule : Rule reg ctx op y n b) (ran : runOp policy s m op = .ok out)
    (safe : unchecked b → out.ok) :
    Follows ctx p base m c b out y n := by
  cases rule with
  | window shape dst fst snd => exact opening st shape dst fst snd ran
  | item shape dst idx edge =>
    exact selecting st shape dst idx ran (edge.imp_right fun missed => safe (by rw [missed]; rfl))
  | @copy root t dst _ _ x place via ptr from_ path kind_ bound =>
    obtain ⟨_,raw,_⟩ := Result.bind_ok ran
    obtain ⟨_,access,_⟩ := Result.bind_ok raw
    obtain ⟨_,root_,_⟩ := Result.bind_ok access
    obtain ⟨_,got,_⟩ := Result.bind_ok root_
    obtain ⟨d,v,rfl,view,item⟩ := Ready.item st.ready from_ got
    obtain ⟨val,u,fields,read,held⟩ := item.load (req := ctx.alignments) path
    have value : readPlace s x.slot place = .ok val := by
      simp [readPlace,readRoot,got,ptr,fields,bind,Except.bind,pure,Except.pure]
    rw [scalar value] at ran
    cases ran
    have ok : Access p base m val (some u) (ctx.kind dst) := by
      rw [kind_,Locals.target]; cases stage t <;> trivial
    refine ⟨_,rfl,?_,st.put bound (by rw [kind_]; exact held) ok⟩
    simp [C.Objects.Incoming.copy_step via view item.one read,C.Objects.Locals.write,bound,st.store.size]

end Vive.Core.Native.ObjectC.Incoming
