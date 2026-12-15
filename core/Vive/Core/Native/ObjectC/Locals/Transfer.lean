-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Assembly

namespace Vive.Core.Native.ObjectC.Locals
open Reference
open Machine (Scope Match Cells)
open C.Objects.Locals (Block)
open C.Objects.Machine (Loan)
variable {ctx : Scope} {m : Memory} {c : Cells} {s : Slots} {src : Source}

def Follows (ctx : Scope) (base : C.Objects.Machine.Bases) (m : Memory) (c : Cells) (outer : List Cells) (pins : List Nat) (op : Core.Op) (b : Block)
    (out : Effect) (y n : String) :=
  ∃ dest, out.mem = m ∧ b.eval ctx.vars c outer base m.regions = some ⟨if out.ok then y else n,dest,m.regions⟩ ∧
    Match ctx base m out.slots dest ∧ Signal ctx dest outer (after pins op out.ok) (b.gives out.ok) ∧
    Machine.Change c (Machine.writesSlot op) (b.gives out.ok) dest

private theorem present (read : readPlace s i path_ = .ok x) : ∃ v, liveAt s i = .ok v := by
  obtain ⟨_,h,_⟩ := Result.bind_ok read
  obtain ⟨_,h,_⟩ := Result.bind_ok h
  exact ⟨_,h⟩

private theorem named (h : ctx.kind i = target t) : i < ctx.vars.length :=
  Scope.named h (by unfold target; cases stage t <;> simp)

private theorem loaned (dst : ctx.kind i = .reference sh) (st : Match ctx base m s c) (in_ : i < ctx.vars.length)
    (item : Holds ctx c outer pins p sh v) :
    Match ctx base m (s.set! i (some (.reference v))) (c.set! i (some (.loan p))) ∧
    Signal ctx (c.set! i (some (.loan p))) outer pins (some i) ∧
    Machine.Change c (some i) (some i) (c.set! i (some (.loan p))) := by
  refine ⟨st.updated in_ ?_,keep item.origin dst (by rw [st.size]; exact in_),.set rfl⟩
  rw [dst]; exact .loan item.extent item.fields

theorem selected (xs : List Value) (h : readFields (.record xs) [i] = .ok v) : xs[i]? = some v := by
  cases loc : xs[i]? <;> simp [readFields,loc] at h
  exact congrArg some (Except.ok.inj h)

theorem card (im : Machine.Packed d (.array n t) off val) : ∃ vs, val = .record vs ∧ vs.length = n := by
  cases im with
  | fields _ len _ => exact ⟨_,rfl,by simpa [ObjectCodec.parts] using len⟩

private theorem logical (read : readArg s idx = .ok j) (live : liveAt s slot = .ok (wrapped indirect (.record vs))) :
    runOp policy s m (.borrowCell dst slot idx) = .ok
      (match vs[j.toNat]? with | some v => ⟨true,s.set! dst (some (.reference v)),m⟩ | none => ⟨false,s,m⟩) := by
  cases h : vs[j.toNat]? <;> cases p : indirect <;>
    simp [runOp,read,live,wrapped,p,h,bind,Except.bind,pure,Except.pure]

/-- The C address can designate an array in its own slot or a
    member of another object. Pin the physical owner on success. -/
theorem cell (test : cellEdge count i n no) (st : Match ctx base m s c) (dst : ctx.kind d = .reference elem) (idx : ctx.words.arg i = some term)
    (live : liveAt s slot = .ok (wrapped indirect (.record vs))) (len : vs.length = count)
    (get : ∀ j, j < count → ∃ q v, vs[j]? = some v ∧
      src.locate c outer (j*elem.layout.size) elem.layout.size = some q ∧ Holds ctx c outer (src.slot::pins) q elem v)
    (ran : runOp policy s m (.borrowCell d slot i) = .ok out) :
    Follows ctx base m c outer pins (.borrowCell d src.slot i) (.cell d src term count elem.layout.size y no) out y n := by
  obtain ⟨j,read,_⟩ := Result.bind_ok ran
  have ref := (logical read live).symm.trans ran
  have target_ := Machine.Eval.word (base := base) (st.arg read idx)
  have bound := Scope.named dst
  by_cases small : j.toNat < count
  · obtain ⟨_,_,hit,pos,valid⟩ := get _ small
    rw [hit] at ref
    cases ref
    refine ⟨_,rfl,?_,loaned dst st bound valid⟩
    simp [Block.eval,C.Objects.Locals.write,st.size,target_,Nat.not_le.mpr small,pos,bound]
  · have checked : no = some n := by
      cases no with
      | some l => simpa [cellEdge] using test
      | none =>
        cases i <;> simp [cellEdge] at test
        cases Except.ok.inj read
        contradiction
    rw [checked]
    have tooFar : ¬ j.toNat < vs.length := by simpa only [len] using small
    rw [getElem?_neg vs j.toNat tooFar] at ref
    cases ref
    refine ⟨c,rfl,?_,st,silent rfl,.same⟩
    simp [Block.eval,target_,Nat.le_of_not_gt small]

theorem numeric : Machine.introduced none i (C.Objects.Locals.copy k p w) := by cases k <;> trivial

private theorem readExpr (from_ : reads expr = some (slot,place)) :
    scalarResult s expr = scalarResult s (.project slot place) := by
  cases expr <;> cases from_
  · simp [scalarResult,readPlace,plain,readRoot,readFields,bind,Except.bind,pure,Except.pure]
    cases liveAt s _ <;> rfl
  · rfl

theorem transfer (st : Match ctx base m s c) (sig_ : Frozen ctx c outer pins) (rule : Rule ctx op y n b)
    (ran : runOp policy s m op = .ok out) : Follows ctx base m c outer pins op b out y n := by
  cases rule with
  | move spec dst =>
    have bound := named dst
    obtain ⟨v,live,done⟩ := Result.bind_ok ran
    obtain ⟨p,val,read,source,img⟩ := use st sig_ spec live
    simp [readPlace,plain,readRoot,readFields,live,bind,Except.bind,pure,Except.pure] at read
    subst val
    cases done
    have data := materialize (req := ctx.alignments) (base := base) (m := m) img.fields (spec.path.form spec.parent.2).1 img.extent
    refine ⟨_,rfl,?_,(st.clear _).updated bound (dst.symm ▸ data),silent rfl,.set numeric⟩
    simp [Block.eval,C.Objects.Locals.write,st.size,source,bound]
  | @flag i val _ _ dst =>
    have bound := Scope.named dst
    cases ran
    have scalar : Machine.Holds ctx.alignments base m (ctx.kind i) (.word (if val then 1 else 0)) (.number (if val then 1 else 0)) := by
      rw [dst]; exact .number .word (by cases val <;> decide)
    refine ⟨_,rfl,?_,st.updated bound scalar,silent rfl,.set trivial⟩
    simp [Block.eval,C.Objects.Locals.write,st.size,bound]
  | pack form =>
    obtain ⟨_,input,done⟩ := Result.bind_ok ran
    cases done
    obtain ⟨data,assemble_,ok⟩ := form.resulting (Items.all input) st
    have bound := form.form.2.2.1
    refine ⟨_,rfl,?_,(st.retire _).updated bound ok,silent rfl,.set trivial⟩
    simp [Block.eval,C.Objects.Locals.write,assemble_,st.size,bound]
  | fill form =>
    obtain ⟨_,input,done⟩ := Result.bind_ok ran
    cases done
    obtain ⟨data,assemble_,ok⟩ := form.resulting (Items.repeated input) st
    have bound := form.form.2.2.1
    refine ⟨_,rfl,?_,st.updated bound ok,silent rfl,.set trivial⟩
    simp [Block.eval,C.Objects.Locals.write,assemble_,st.size,bound]
  | incoming source spec via shape path_ dst =>
    have bound := named dst
    simp only [runOp,readExpr source] at ran
    obtain ⟨_,got,_⟩ := Result.bind_ok ran
    obtain ⟨_,h,_⟩ := Result.bind_ok got
    obtain ⟨_,live⟩ := present h
    obtain ⟨_,where_,held⟩ := st.live (Machine.Scope.named spec) live
    rw [spec] at held
    cases held with
    | element _ region one fit fields =>
      obtain ⟨val,read,image⟩ := path_.load fields
      obtain ⟨aligned,space⟩ := path_.form shape
      simp [scalarResult,readPlace,readRoot,live,via.1,read,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      have put := materializeAt (req := ctx.alignments) (base := base) (m := m) image aligned (by omega)
      refine ⟨_,rfl,?_,st.updated bound (dst.symm ▸ put),silent rfl,.set ?_⟩
      · rw [C.Objects.Locals.copy_incoming via.2 where_ one region (by omega)]
        simp [C.Objects.Locals.write,st.size,bound]
      · unfold C.Objects.Locals.copyAt; split <;> trivial
  | copy source spec dst =>
    have bound := named dst
    simp only [runOp,readExpr source] at ran
    obtain ⟨_,got,_⟩ := Result.bind_ok ran
    obtain ⟨_,h,_⟩ := Result.bind_ok got
    obtain ⟨_,live⟩ := present h
    obtain ⟨p,val,read,source,img⟩ := use st sig_ spec live
    simp [runOp,scalarResult,read,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    refine ⟨_,rfl,?_,st.updated bound (dst.symm ▸ materialize img.fields (spec.path.form spec.parent.2).1 img.extent),silent rfl,.set numeric⟩
    simp [Block.eval,C.Objects.Locals.write,st.size,source,bound]
  | borrow spec dst =>
    have bound := Scope.named dst
    obtain ⟨_,got,_⟩ := Result.bind_ok ran
    obtain ⟨_,live⟩ := present got
    obtain ⟨p,val,read,source,img⟩ := use st sig_ spec live
    simp [runOp,read,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    refine ⟨_,rfl,?_,loaned dst st bound img⟩
    simp [Block.eval,C.Objects.Locals.write,st.size,source,bound]
  | @address t i _ _ x via off source dst =>
    have bound := Scope.named dst
    obtain ⟨_,got,_⟩ := Result.bind_ok ran
    obtain ⟨v,live⟩ := present got
    simp [runOp,readPlace,plain,readRoot,readFields,live,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    unfold Scope.scalar at source
    cases form : stage (.scalar t) <;> simp only [form] at source
    obtain ⟨_,at_,held⟩ := st.live (Scope.named source.1) live
    rw [source.1] at held
    cases held with
    | @number _ raw _ val stored =>
      let p := Loan.mk x.slot 0 (.scalar (ObjectShape.scalar t).layout.size raw) 0 1
      have size : p.captured.size = (ObjectShape.scalar t).layout.size := by
        simp [p,Loan.captured,C.Objects.Machine.Backing.bytes,ByteArray.size]
      have origin : Bound ctx c outer (x.slot::pins) p :=
        ⟨fun _ => ⟨source.1.symm ▸ Home.scalar form,.head _⟩,Option.join_eq_some.mpr at_⟩
      have img : Holds ctx c outer (x.slot::pins) p (.scalar t) v :=
        ⟨origin,by simp [size,p],by
          refine .scalar ⟨val,by simpa [form] using stored⟩ ?_
          intro j small
          simp [p,Loan.captured,C.Objects.Machine.Backing.bytes,ObjectCodec.fetch,ObjectCodec.lane,small]⟩
      refine ⟨_,rfl,?_,loaned dst st bound img⟩
      simp [Block.eval,C.Objects.Locals.Source.locate,C.Objects.Locals.Source.owner,via,off,at_,
        C.Objects.Machine.Backing.get?,p,guard,Loan.captured,C.Objects.Machine.Backing.bytes,ByteArray.size,
        C.Objects.Locals.write,st.size,bound]
  | @cell count elem _ _ _ _ _ _ x parent start dst idx test =>
    obtain ⟨j,read,rest⟩ := Result.bind_ok ran
    obtain ⟨_,live,_⟩ := Result.bind_ok rest
    obtain ⟨p,item,at_,eq,old⟩ := owner st sig_ parent live
    obtain ⟨vs,rfl,len⟩ := card old.fields
    rw [eq] at live
    apply cell test st dst idx live len _ ran
    intro k small
    have path : ObjectCodec.Path (.array count elem) [k] elem (x.offset+k*elem.layout.size) := by
      simp only [start,Nat.zero_add]
      exact ObjectCodec.Path.item small
    obtain ⟨q,v,fields,pos,valid⟩ := child at_ old path parent.2
    exact ⟨q,v,selected vs fields,pos,valid⟩

end Vive.Core.Native.ObjectC.Locals
