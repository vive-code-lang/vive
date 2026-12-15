-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Integer
import ViveProofs.Renderer.Words.Narrow
import ViveProofs.Renderer.Words.Progress
import Vive.Core.Native.ObjectC.Partition.Transfer

namespace ViveProofs.Renderer.Objects.Member
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Locals (Member)
open ObjectC.Partition (homes inputs Ready)
open C.Objects (encode memcpy)
open Arithmetic (InRange meaning meaning_range)

variable {ctx : Scope} {f : Member} {op : IntOp} {c : Cells} {s : Slots} {m : Memory}

private theorem unchanged {bits : UInt64} (data : Packed bytes (.scalar t) off v) (raw : Reference.ObjectCodec.Carrier v bits)
    (room : off+(ObjectShape.scalar t).layout.size ≤ bytes.size) :
    let n := (ObjectShape.scalar t).layout.size
    memcpy (encode n bits) bytes 0 off n = bytes := by
  cases data with
  | fields shape _ _ => cases shape
  | scalar leaf value =>
    cases Option.some.inj (leaf.1.raw.symm.trans raw.raw)
    apply congrArg ByteArray.mk
    apply Array.ext_getElem?
    intro j
    by_cases hit : off ≤ j ∧ j < off + (ObjectShape.scalar t).layout.size
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hit.1
      have small : i < (ObjectShape.scalar t).layout.size := by omega
      change (memcpy (encode (ObjectShape.scalar t).layout.size bits) bytes 0 off (ObjectShape.scalar t).layout.size).data[off+i]? = _
      rw [C.Objects.memcpy_in small (by simpa [encode]) (by omega),Nat.zero_add]
      exact (C.Objects.buffer_byte small).trans (value i small).symm
    · exact C.Objects.memcpy_out hit

private structure Prior (f : Member) (d : Nat) (s : Slots) (c : Cells) (n : Int) : Prop where
  initial : f.old c = some n
  range : InRange f.rep n
  value : ∀ w, readInteger s (.reg d) = .ok w → w = intWord n
  same : ∃ bytes, C.Objects.Locals.memberBytes c f.home.slot f.home.offset (f.rep.bits/8) (intWord n) = some bytes ∧
    c.set! f.home.slot (some (.inline bytes)) = c

private theorem prior (prev : Ready ctx (some row) s c) (root : row.owner = f.home.slot)
    (member_ : ((.scalar t,f.home.offset),d) ∈ (Reference.ObjectCodec.parts row.shape).zip row.slots)
    (stage_ : ObjectC.stage (.scalar t) = some (.integer f.rep)) :
    ctx.vars.length ≤ d ∧ ∃ n, Prior f d s c n := by
  obtain ⟨hidden,bytes,item,parent,live,_,room,packed⟩ := ObjectC.Partition.contents prev member_
  rw [root] at parent
  have width := ObjectC.stageWidth stage_
  change (ObjectShape.scalar t).layout.size = f.rep.bits/8 at width
  let n := (C.Scalar.CType.fixed f.rep).convert (C.Objects.load bytes f.home.offset (f.rep.bits/8)).toNat
  have raw := ObjectC.Locals.carry packed stage_
  rw [width] at raw
  change Reference.ObjectCodec.Carrier item (intWord n) at raw
  have keeps := unchanged packed raw room
  rw [width] at room keeps
  refine ⟨hidden,n,by simp [Member.old,parent,room,guard,n],convert_range _ _,?_,bytes,?_,?_⟩
  · intro w got
    obtain ⟨_,held_,r⟩ := Workers.raw_read got
    cases Option.some.inj (Option.some.inj (held_.symm.trans live))
    exact Option.some.inj ((carrier r).raw.symm.trans raw.raw)
  · simp [C.Objects.Locals.memberBytes,parent,room,guard,keeps]
  · apply Array.ext_getElem?
    intro i
    by_cases h : i = f.home.slot
    · subst i
      have len := (Array.getElem?_eq_some_iff.mp parent).1
      simp [Array.set!_eq_setIfInBounds,len,parent]
    · exact Array.getElem?_setIfInBounds_ne (Ne.symm h)

private theorem exterior (visible : ctx.integer rep arg) (hidden : ctx.vars.length ≤ d) :
    (homes ctx d f).arg arg = ctx.homes.arg arg := by
  cases arg with
  | lit => rfl
  | reg i =>
    have small := Scope.named visible.1
    have apart : i ≠ d := by omega
    simp [ScalarC.Homes.arg,homes,Scope.homes,apart]

private theorem read (src : ctx.homes.arg arg = some e)
    (value : Renderer.Eval (inner ctx c rep) (.cast ty e) ty n) :
    Renderer.Eval ((C.Scalar.State.enter decls (f.store ctx.vars c)).lookup (f.address ctx.vars)) (.cast ty e) ty n := by
  cases arg with
  | lit w => cases src; exact value
  | reg i =>
    obtain ⟨p,home,expr⟩ := Option.bind_eq_some.mp src
    cases expr
    have apart : p ≠ f.place := by rintro rfl; exact Scope.direct home rfl
    have small := Scope.bound home
    have ne : ctx.vars.length ≠ i := by omega
    simpa [Renderer.Eval,Scope.homes,inner,initial,C.Scalar.Expr.eval,C.Scalar.State.enter,C.Scalar.State.lookup,Member.address,
      apart,Member.store,Scope.index home,position home,C.Scalar.put,ne] using value

private theorem operand (st : Match ctx base m s c) (hidden : ctx.vars.length ≤ d) (old : Prior f d s c v)
    (admitted : ObjectC.Partition.operand ctx f d src target arg) (select_ : (homes ctx d f).arg arg = some e)
    (rep : target = src ∨ target = IntDomain.word.rep) (bits : UInt64) (got : readInteger s arg = .ok bits) :
    ∃ n, bits = intWord n ∧ InRange target n ∧ ∀ decls,
      Renderer.Eval ((C.Scalar.State.enter decls (f.store ctx.vars c)).lookup (f.address ctx.vars))
        (.cast (.fixed target) e) (.fixed target) n := by
  rcases admitted with visible | ⟨rfl,rfl⟩
  · rw [exterior visible hidden] at select_
    obtain ⟨n,eq,fit,_,outer⟩ := argument st visible select_ got f.rep rep
    exact ⟨n,eq,fit,fun _ => read select_ outer⟩
  · simp [homes,ScalarC.Homes.arg] at select_
    subst e
    refine ⟨v,old.value _ got,old.range,?_⟩
    intro decls
    apply cast_bits (t := .fixed f.rep) (v := v) _ rfl old.range
    simp [Renderer.Eval,C.Scalar.Expr.eval,C.Scalar.State.lookup,C.Scalar.State.enter,
      Member.address,Member.store,C.Scalar.put,old.initial]

private theorem facts (st : Match ctx base m s c) (hidden : ctx.vars.length ≤ slot) (old : Prior f slot s c v) (types : inputs ctx slot f op x y)
    (args : (homes ctx slot f).operands x y d = some h)
    (home : (homes ctx slot f).place d = some place)
    (ran : runOp policy s m (.scalar d (.integer op x y)) = .ok out) :
    let store := f.store ctx.vars c
    let addr := f.address ctx.vars
    ∃ a b, out = resultOf d op.dst s m (meaning op a b) ∧ h.dst = place ∧
      ∀ decls, let get := (C.Scalar.State.enter decls store).lookup addr
        Renderer.Eval get (.cast (.fixed op.src) h.left) (.fixed op.src) a ∧
        Renderer.Eval get (.cast (.fixed op.rightRep) h.right) (.fixed op.rightRep) b := by
  obtain ⟨lhs,rhs,dst⟩ := operands args
  have target := Option.some.inj (dst.symm.trans home)
  obtain ⟨a,b,eq,l,r⟩ := resolveInteger types.1 ran
    (operand st hidden old types.2.1 lhs (.inl rfl))
    (operand st hidden old types.2.2 rhs (right_domain ctx op y))
  exact ⟨a,b,eq,target,fun decls => ⟨l decls,r decls⟩⟩

private theorem restore (size : c.size = vs.length) (value : C.Scalar.Cell) :
    C.Objects.Machine.restore c (C.Scalar.put (C.Objects.Machine.project vs c) vs.length value) = c := by
  apply Array.ext
  · simp [C.Objects.Machine.restore]
  · intro i _ bound
    have ne : vs.length ≠ i := by omega
    simp [C.Objects.Machine.restore,C.Scalar.put,ne,C.Objects.Machine.external_project vs c i bound]

private theorem put (store : C.Scalar.Store) (i : Nat) (old fresh : C.Scalar.Cell) :
    C.Scalar.put (C.Scalar.put store i old) i fresh = C.Scalar.put store i fresh := by
  funext j
  by_cases same : i = j <;> simp [C.Scalar.put,same]

/-- The same word expression may name both the in-place member
    and declared scalar cells of this activation. -/
private theorem wordValue (st : Match ctx base m s c) (old : Prior f slot s c v)
    (wide : f.rep = IntDomain.word.rep)
    (expr : (ObjectC.Partition.wordHomes ctx slot f).arg a = some e) (got : readArg s a = .ok w) :
    Workers.WordVal ((C.Scalar.State.enter [] (f.store ctx.vars c)).lookup (f.address ctx.vars)) e w := by
  cases a with
  | lit bits =>
    cases expr
    cases got
    exact eval_literal (word_range w)
  | reg i =>
    obtain ⟨u,live,eq⟩ := Result.bind_ok got
    cases u <;> cases eq
    obtain ⟨p,at_,end_⟩ := Option.bind_eq_some.mp expr
    cases end_
    by_cases member_ : i = slot
    · subst i
      simp [ObjectC.Partition.wordHomes] at at_
      subst p
      have read_ : readInteger s (.reg slot) = .ok w := by simp [readInteger,live,bind,Except.bind,pure,Except.pure]
      have repr := old.value _ read_
      have fits : InRange IntDomain.word.rep v := wide ▸ old.range
      have same : (w.toNat : Int) = v := repr ▸ Workers.decoded v fits
      simp [ObjectC.Partition.wordHomes,Workers.WordVal,Renderer.Eval,C.Scalar.Expr.eval,C.Scalar.State.lookup,C.Scalar.State.enter,
        Member.address,Member.store,C.Scalar.put,old.initial,wide,same]
      rfl
    · simp only [ObjectC.Partition.wordHomes,if_neg member_] at at_
      obtain ⟨home,shape⟩ := Scope.access at_
      obtain ⟨_,pos,has⟩ := st.live (Scope.bound home) live
      rw [shape.1] at has
      cases has with
      | number item _ =>
        cases item
        obtain ⟨_,_,store⟩ := projected (c := c) shape home
        have apart : p ≠ f.place := by rintro rfl; exact Scope.direct home rfl
        have small := Scope.bound home
        simp [ObjectC.Partition.wordHomes,Workers.WordVal,Renderer.Eval,C.Scalar.Expr.eval,C.Scalar.State.enter,C.Scalar.State.lookup,
          Member.address,apart,Scope.index home,Member.store,C.Scalar.put,show ctx.vars.length ≠ i by omega,
          store,pos,C.Objects.Machine.unpack,C.Objects.Machine.ctype,
          show C.Scalar.CType.fixed IntDomain.word.rep = .u64 from rfl,Workers.word_cast,intWord_nat]

open ObjectC.Partition (MemberUpdate)
open ScalarC.Workers (Formula)

private theorem evaluated (st : Match ctx base m s c) (hidden : ctx.vars.length ≤ slot) (old : Prior f slot s c v)
    (trace : Reference.History p policy q init pc s) (available : ∀ form : Formula, action = form.source d → Words.Readable s form)
    (step_ : MemberUpdate ctx q pc slot d yes no f domain action body)
    (writable_ : Writable (f.store ctx.vars c) (f.address ctx.vars) place domain.rep)
    (home : (homes ctx slot f).place d = some place)
    (ran : runOp policy s m action = .ok out) :
    let store := f.store ctx.vars c
    let addr := f.address ctx.vars
    ∃ value, out = resultOf d domain s m value ∧ (∀ n, value = some n → InRange domain.rep n) ∧
      body.exec addr store = some (finish store addr place domain.rep (C.label yes) (C.label no) value) := by
  cases step_ with
  | @integer op _ _ _ types calc_ =>
    obtain ⟨value,writes⟩ := writable_
    cases calc_ with
    | checked same cert =>
      obtain ⟨a,b,eq,target,reads⟩ := facts st hidden old types cert.inputs home ran
      rw [←target] at writes
      have ready : Reads (f.store ctx.vars c) (f.address ctx.vars) cert.args op.src op.rightRep op.dst.rep a b :=
        ⟨(reads _).1,(reads _).2,value,writes⟩
      have did := block_correct (yes := C.label yes) (no := C.label no) cert.selected (commonType same) types.1 ready
      rw [←Option.some.inj cert.parsed,target] at did
      exact ⟨_,eq,fun _ h => meaning_range types.1 h,did⟩
    | plain common cert =>
      obtain ⟨a,b,eq,target,reads⟩ := facts st hidden old types cert.inputs home ran
      rw [←target] at writes
      obtain ⟨v,ans,did⟩ := Plain.runs (yes := C.label yes) cert.selected common (fun _ => rfl) (reads []).1 (reads []).2 writes
      rw [←Option.some.inj cert.parsed,target] at did
      exact ⟨_,eq,fun _ h => meaning_range types.1 h,by rw [ans];exact did⟩
  | word form wide target expr =>
    cases Option.some.inj (target.symm.trans home)
    obtain ⟨num,value⟩ := Words.formula_reads_of (available form rfl)
    have reads : Words.OperandValues (ObjectC.Partition.wordHomes ctx slot f)
        ((C.Scalar.State.enter [] (f.store ctx.vars c)).lookup (f.address ctx.vars)) s form :=
      fun _ _ _ _ arg read => wordValue st old wide arg read
    obtain ⟨ty,got⟩ := Words.Narrow.rendered_of (fun plan => plan.upper_on_visit trace.toRaw) reads
      (fun _ pos _ _ place read => ⟨.u64,reads _ pos place read⟩) expr value
    have fit : InRange IntDomain.word.rep num.toNat := word_range num
    rw [Words.formula_run value] at ran
    cases ran
    refine ⟨some num.toNat,?_,fun _ eq => Option.some.inj eq ▸ fit,?_⟩
    · rw [resultOf,intWord_nat]
      rfl
    · unfold Renderer.Eval at got
      rw [C.Scalar.Fragment.exec_specified, execute_cons, C.Scalar.Action.exec, got]
      simp only [bind,Option.bind]
      rw [write_outer (s := C.Scalar.State.enter [] (f.store ctx.vars c)) writable_ fit]
      rfl

theorem test (st : Match ctx base m s c) (held : Ready ctx (some row) s c)
    (read : ¬f.writing) (wide : f.rep = IntDomain.word.rep) (site : ObjectC.Partition.position row slot f)
    (form : ObjectC.Partition.test ctx slot f fn a b yes no = some body) (ran : runOp policy s m (.cmp fn a b) = .ok out) :
    out.mem = m ∧ out.slots = s ∧ (C.Objects.Locals.Block.integer f body).eval ctx.vars c outer base m.regions =
      some ⟨if out.ok then C.label yes else C.label no,c,m.regions⟩ := by
  obtain ⟨root,⟨⟨leaf,off⟩,idx⟩,member_,rfl,rfl,rep⟩ := site
  obtain ⟨ty,rfl⟩ : ∃ ty, leaf = .scalar ty := by cases leaf <;> first | exact ⟨_,rfl⟩ | contradiction
  obtain ⟨_,v,old⟩ := prior held root member_ rep
  obtain ⟨_,left,more⟩ := Option.bind_eq_some.mp form
  obtain ⟨_,right,end_⟩ := Option.bind_eq_some.mp more
  cases end_
  obtain ⟨x,l,rest⟩ := Result.bind_ok ran
  obtain ⟨z,r,choose⟩ := Result.bind_ok rest
  cases choose
  have term := Words.cmp fn (wordValue st old wide left l) (wordValue st old wide right r)
  refine ⟨rfl,rfl,?_⟩
  rw [C.Objects.Locals.Block.eval,C.Scalar.Fragment.exec_specified,execute_cons,branch_exec term]
  cases fn.eval x z <;> simp [execute_nil,C.Scalar.State.enter,Member.commit,read,Member.store,restore st.size]

open ObjectC.Partition (Ready destination phase)
open ObjectC.Locals (Frozen)

/-- Interpret the checked arithmetic on the physical field. On success
    the parent contains the new bytes. On refusal all fields survive. -/
theorem transfer (st : Match ctx base m s c) (held : Ready ctx (some row) s c) (frozen : Frozen passed need ctx c outer pins)
    (dest : destination plan pins yes no row d f domain)
    (trace : Reference.History p policy q init pc s) (available : ∀ form : Formula, action = form.source d → Words.Readable s form)
    (step_ : MemberUpdate ctx q pc d d yes no f domain action body) (ran : runOp policy s m action = .ok out) :
    out.mem = m ∧ ∃ vals, Match ctx base m out.slots vals ∧
      Ready ctx (phase plan (if out.ok then yes else no)) out.slots vals ∧ Frozen passed need ctx vals outer pins ∧
      (C.Objects.Locals.Block.integer f body).eval ctx.vars c outer base m.regions =
        some ⟨if out.ok then C.label yes else C.label no,vals,m.regions⟩ := by
  obtain ⟨writing,typed,succ_,fail_,free,root,⟨⟨leaf,off⟩,slot⟩,member_,rfl,rfl,rep⟩ := dest
  obtain ⟨ty,rfl⟩ : ∃ ty, leaf = .scalar ty := by cases leaf <;> first | exact ⟨_,rfl⟩ | contradiction
  have ok := (held.2 row rfl).shape
  obtain ⟨hidden,v,old⟩ := prior held root member_ rep
  have limit : row.owner < c.size := st.size.symm ▸ ok.visible
  have writable_ : Writable (f.store ctx.vars c) (f.address ctx.vars) f.place domain.rep :=
    ⟨some v,by simp [Member.address,Member.store,C.Scalar.put,writing,typed,old.initial]⟩
  obtain ⟨value,rfl,fits,did⟩ := evaluated st hidden old trace available step_ writable_ (by simp [homes]) ran
  simp only [C.Objects.Locals.Block.eval,did,Option.some_bind]
  cases value with
  | none =>
    refine ⟨rfl,c,st,fail_.symm ▸ held,frozen,?_⟩
    obtain ⟨bytes,edit,same⟩ := old.same
    rw [Array.set!_eq_setIfInBounds] at same
    simp [resultOf,finish,Member.commit,writing,Member.store,restore st.size,C.Scalar.put,old.initial,
      edit,same,C.Objects.Locals.write,root ▸ limit]
  | some value =>
    have fit := fits value rfl
    have stored : ObjectC.Machine.Leaf ty (integerValue domain (intWord value)) (intWord value) := by
      refine ⟨carrier (Workers.stored fit).1,?_⟩
      intro k sel
      cases Option.some.inj (sel.symm.trans rep)
      rw [typed]
      exact output fit
    obtain ⟨data,edit,match_,next⟩ := ObjectC.Partition.assign st held member_ stored
    have size := ObjectC.stageWidth rep
    change (ObjectShape.scalar ty).layout.size = f.rep.bits/8 at size
    rw [size] at edit
    have safe : ObjectC.Locals.free pins (some row.owner) := by
      intro i hi h
      exact free (Option.some.inj h ▸ hi)
    have same := frozen.update (ObjectC.Machine.Change.set (origin := none) (v := .inline data) trivial)
      safe (fun _ h => h) (ObjectC.Locals.silent rfl)
    refine ⟨rfl,_,match_,succ_.symm ▸ next,same,?_⟩
    simp [resultOf,finish,written,Member.commit,writing,Member.address,Member.store,put,restore st.size,
      C.Scalar.put,←root,edit,C.Objects.Locals.write,limit]

/-- A conversion can read the same field into a separate numeric
    result. The opened record and every other cell survive. -/
theorem convert (st : Match ctx base m s c) (held : Ready ctx (some row) s c)
    (src : ObjectC.Partition.source ctx row slot d f domain)
    (trace : Reference.History p policy q init pc s) (available : ∀ form : Formula, action = form.source d → Words.Readable s form)
    (step_ : MemberUpdate ctx q pc slot d yes no f domain action body) (ran : runOp policy s m action = .ok out) :
    out.mem = m ∧ ∃ vals, Match ctx base m out.slots vals ∧ Change c (writesSlot action) none vals ∧
      (C.Objects.Locals.Block.integer f body).eval ctx.vars c outer base m.regions =
        some ⟨if out.ok then C.label yes else C.label no,vals,m.regions⟩ := by
  rw [step_.writes]
  obtain ⟨writing,cell,mutable_,root,⟨⟨leaf,off⟩,idx⟩,member_,rfl,rfl,rep⟩ := src
  obtain ⟨ty,rfl⟩ : ∃ ty, leaf = .scalar ty := by cases leaf <;> first | exact ⟨_,rfl⟩ | contradiction
  obtain ⟨hidden,v,old⟩ := prior held root member_ rep
  obtain ⟨p,valid⟩ : ∃ p, (homes ctx idx f).place d = some p := by
    cases step_ with
    | word _ _ target _ => exact ⟨_,target⟩
    | integer _ form => cases form <;> rename_i _ cert <;> exact ⟨_,(operands cert.inputs).2.2⟩
  have limit := Scope.named cell.1
  have home : ctx.home d = some p := by simpa [homes,show d ≠ idx by omega] using valid
  have apart : p ≠ f.place := by rintro rfl; exact Scope.direct home rfl
  have loc : f.address ctx.vars p = d := by simp [Member.address,apart,Scope.index home]
  have writable_ : Writable (f.store ctx.vars c) (f.address ctx.vars) p domain.rep := by
    obtain ⟨u,ok⟩ := writable (c := c) cell mutable_ home
    refine ⟨u,?_⟩
    simpa [loc,Member.store,C.Scalar.put,position home,show ctx.vars.length ≠ d by omega] using ok
  obtain ⟨value,rfl,fits,did⟩ := evaluated st hidden old trace available step_ writable_ valid ran
  simp only [C.Objects.Locals.Block.eval,did,Option.some_bind]
  cases value with
  | none =>
    refine ⟨rfl,c,st,.same,?_⟩
    simp [resultOf,finish,Member.commit,writing,Member.store,restore st.size]
  | some value =>
    have fit := fits value rfl
    refine ⟨rfl,_,updatedInteger st cell home fit fit,.set trivial,?_⟩
    simp [resultOf,finish,written,Member.commit,writing,loc,C.Objects.Machine.inserted,Member.store,restore st.size]

end ViveProofs.Renderer.Objects.Member
