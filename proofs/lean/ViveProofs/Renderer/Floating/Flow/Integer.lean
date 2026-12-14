-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Reachability
import ViveProofs.Renderer.Workers.Integer
import ViveProofs.Renderer.Floating.Flow.Transfers

/-! Checked and total integer operations in a mixed worker use the
    scalar certificates. The physical object supplies the signed
    mathematical value when Reference stores its two's complement. -/
namespace ViveProofs.Renderer.Floating.Flow
open Vive.Core Native Reference Reference.Machine Typed
open Vive.C.Scalar (Variable Address Store CType Cell Number State Expr)
open Native.FloatingC.Flow (Places homes rawHomes)
open Native.ScalarC.Workers (ArgTypeAt)
open Arithmetic (InRange Representable AtPhysicalFrame AtFrame)
variable {vars vs : Places} {addr : Address} {store : Store} {slots : Slots}
variable {q : CheckedProc} {op : IntOp}

theorem convert_integer (fit : InRange rep value) :
    (CType.fixed rep).convert (intWord value).toNat = value := by
  change Arithmetic.represent rep _ = _
  rw [← Arithmetic.decode_encode,intWord_nat,Arithmetic.decode_exact _ _ fit]

private theorem physical_integer (fit : InRange rep value) :
    physical (.fixed rep) (.word (intWord value)) ⟨.u64,(intWord value).toNat⟩ = ⟨.fixed rep,value⟩ := by
  have eq := convert_integer fit
  rw [physical_input _ (by rw [eq]),Vive.C.Scalar.converted,eq]

theorem physical_return (fit : InRange d.rep value) :
    ∃ n, representation (integerValue d (intWord value)) = some n ∧
      physical (.fixed d.rep) (integerValue d (intWord value)) n = ⟨.fixed d.rep,value⟩ := by
  by_cases h : d = IntDomain.octet
  · subst d
    change 0 ≤ value ∧ value ≤ 255 at fit
    have eq : ((intWord value).toUInt8.toNat : Int) = value := by
      rw [UInt64.toNat_toUInt8,Arithmetic.encode_nat]
      omega
    refine ⟨⟨_,(intWord value).toUInt8.toNat⟩, rfl, ?_⟩
    change Number.mk _ (intWord value).toUInt8.toNat = _
    rw [eq]
  · simp only [integerValue,beq_iff_eq,if_neg h]
    exact ⟨_,rfl,physical_integer fit⟩

private theorem argumentValue (target : t = r ∨ t = IntDomain.word.rep)
    (fit : InRange r n) (value : w = intWord n) : ∃ v, InRange t v ∧ w = intWord v := by
  cases target with
  | inl h => exact ⟨n,h.symm ▸ fit,value⟩
  | inr h => exact ⟨w.toNat,h.symm ▸ (Arithmetic.count_word w).1,(intWord_nat w).symm⟩

private theorem integerArg {arg : Arg} (live : Space vs addr store slots)
    (kind : ArgTypeAt vs r arg) (target : t = r ∨ t = IntDomain.word.rep) (matched : (rawHomes vs).arg arg = some e)
    (read : readInteger slots arg = .ok w) :
    ∃ n, InRange t n ∧ w = intWord n ∧ ∀ locals,
      Eval ((State.enter locals store).lookup addr) (.cast (.fixed t) e) (.fixed t) n := by
  cases arg with
  | lit u =>
    have value : w = u := (Except.ok.inj read).symm
    subst w
    change intWord (r.decode u) = u at kind
    cases Option.some.inj matched
    have fit : InRange r (r.decode u) := by
      rw [Arithmetic.decode_eq]; exact Arithmetic.represent_range ..
    obtain ⟨n,ok,bits⟩ := argumentValue target fit kind.symm
    exact ⟨n,ok,bits,fun _ => cast_bits (eval_literal (word_range u)) ((intWord_nat u).trans bits) ok⟩
  | reg i =>
    obtain ⟨var,at_,ty⟩ := Option.map_eq_some'.mp kind
    simp [rawHomes,homes,ScalarC.Homes.arg,at_] at matched
    subst e
    obtain ⟨v,n,got,rep,enc⟩ := integer_bits read
    obtain ⟨_,alloc,stored⟩ := live _ _ at_
    obtain ⟨carrier,rfl⟩ := stored v n got rep
    have fits := physical_fits (t:=var.ty) rep
    have range : InRange r (physical var.ty v n).val := by
      change (CType.fixed r).Fits _
      rw [←carrier] at fits
      rw [←ty]
      exact fits
    have raw := (physical_bits var.ty v n).trans enc
    obtain ⟨value,ok,bits⟩ := argumentValue target range raw.symm
    refine ⟨value,ok,bits,fun locals => ?_⟩
    have loaded : Eval ((State.enter locals store).lookup addr) (.load (.outer var.place))
        var.ty (physical var.ty v n).val := by
      simp [Eval,Expr.eval,State.lookup,State.enter,alloc]
    exact cast_bits loaded (raw.trans bits) ok

private theorem readableReg (state : Realizes g held slots) (occupied : Typing.Holds held i true)
    (dom : (g.ty i).intDomain? = some d) : ∃ w, readInteger slots (.reg i) = .ok w := by
  obtain ⟨v,got,shape⟩ := state.read occupied
  rw [FrameOccupancy.Composition.layout_integer dom] at shape
  unfold FrameOccupancy.Composition.Layout.integer at shape
  split at shape <;> cases shape
  all_goals simp [readInteger,got,bind,Except.bind,pure,Except.pure]

private theorem readableInt (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no)) :
    (∃ w, readInteger slots x = .ok w) ∧ (∃ w, readInteger slots y = .ok w) := by
  obtain ⟨_,st,types,reads,_⟩ := AtFrame.instruction typed here hit Realizes.weaken
  let state := st.retire (.scalar dst (.integer op x y))
  obtain ⟨_,_,d,dom,_,left,right⟩ := types.1
  constructor
  · cases x with
    | lit w => exact ⟨w,rfl⟩
    | reg i =>
      apply readableReg state _ (left.2 ▸ dom)
      apply reads.1
      cases y <;> first | exact .head _ | exact .tail _ (.head _)
  · rcases right with ⟨_,rfl⟩ | ⟨_,right⟩
    · exact ⟨_,rfl⟩
    cases y with
    | lit w => exact ⟨w,rfl⟩
    | reg i =>
      have domain : ∃ d, ((Typing.env p q.decl notes.plan).ty i).intDomain? = some d := by
        unfold Typing.Env.rightArg at right
        split at right
        · exact Option.isSome_iff_exists.mp right.2
        · exact ⟨_,right.2 ▸ dom⟩
      obtain ⟨_,kind⟩ := domain
      apply readableReg state _ kind
      apply reads.1
      cases x <;> exact .head _

theorem divide_zero (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (zero : FloatingC.Flow.DividesByZero op y) :
    op.fn.checked ∧ FloatingC.Flow.canRefuse (.scalar dst (.integer op x y)) ∧
      advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,no,slots⟩ [] mem) ∧
      AtPhysicalFrame p root notes ⟨q,no,slots⟩ := by
  obtain ⟨k,rfl⟩ := zero
  have kind : op.fn = .div ∨ op.fn = .rem := by split at k <;> simp_all
  have decoded : op.src.decode 0 = 0 := by
    generalize op.src = r
    obtain ⟨s,w⟩ := r
    cases s <;> cases w <;> decide
  have refused : Arithmetic.meaning op 0 0 = none := by
    rcases kind with h | h <;> simp [Arithmetic.meaning,h]
  have edge : FloatingC.Flow.canRefuse (.scalar dst (.integer op x (.lit 0))) := by
    rcases kind with h | h <;> simp [FloatingC.Flow.canRefuse,FloatingC.Flow.Widens,h,IntFn.checked]
  obtain ⟨⟨u,got⟩,_⟩ := readableInt typed here hit
  have no : op.eval u 0 = none := by
    rcases kind with h | h <;> simp only [IntOp.eval,h,decoded] <;> rfl
  obtain ⟨_,st,types,reads,flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have ran : runOp policy slots mem (.scalar dst (.integer op x (.lit 0))) = .ok ⟨false,slots,mem⟩ := by
    have z : readInteger slots (.lit 0) = .ok 0 := rfl
    simp [runOp,scalarResult,got,z,no,bind,Except.bind,pure,Except.pure]
  exact ⟨Arithmetic.refusal_checked refused,edge,Machine.advance_of_runOp hit ran,
    flow (.refusal (Arithmetic.refuses_integer refused)) ((st.retire _).scalar types reads ran)⟩

private theorem afterInt (typed : Typing.WellTyped p root notes) (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (valid : Representable op.dst) (ha : InRange op.src a) (hb : InRange op.rightRep b)
    (left : readInteger slots x = .ok (intWord a)) (right : readInteger slots y = .ok (intWord b)) :
    let next := Arithmetic.successor ⟨q,pc,slots⟩ op.dst dst yes no (Arithmetic.meaning op a b)
    advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next next [] mem) ∧
      AtPhysicalFrame p root notes next := by
  obtain ⟨ctx,st,types,reads,flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  let action := Op.scalar dst (.integer op x y)
  let state := st.retire action
  refine ⟨Arithmetic.advance_integer _ hit valid ha hb left right,?_⟩
  cases outcome : Arithmetic.meaning op a b with
  | none =>
    have run : runOp policy slots mem action = .ok ⟨false,slots,mem⟩ := by
      simp [action,runOp,scalarResult, left,right,Arithmetic.eval_eq op a b valid ha hb,outcome,bind,Except.bind,pure,Except.pure]
    exact flow (.refusal (Arithmetic.refuses_integer outcome)) (state.scalar types reads run)
  | some n =>
    have run : runOp policy slots mem action = .ok ⟨true,slots.set! dst (some (integerValue op.dst (intWord n))),mem⟩ := by
      simp [action,runOp,scalarResult,left,right,Arithmetic.eval_eq op a b valid ha hb,outcome,bind,Except.bind,pure,Except.pure]
    exact flow .success (state.scalar types reads run)

theorem checked_step (typed : Typing.WellTyped p root notes)
    (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (live : Space vars addr store slots) (apart : Separate (homes vars) addr dst)
    (types : ScalarC.Workers.TypesAt vars op dst x y)
    (c : ScalarC.Certificate (rawHomes vars) op x y dst (Vive.C.label yes) (Vive.C.label no) (some block)) :
    ∃ a b, InRange op.src a ∧ let decision := Arithmetic.meaning op a b
      let next := Arithmetic.successor ⟨q,pc,slots⟩ op.dst dst yes no decision
      let native := Renderer.finish store addr c.args.dst op.dst.rep (Vive.C.label yes) (Vive.C.label no) decision
      advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next next [] mem) ∧
      AtPhysicalFrame p root notes next ∧ block.exec addr store = some native ∧
      Space vars addr native.store next.slots := by
  have same := Workers.same_types types
  obtain ⟨valid,_,target,tx,ty⟩ := types
  obtain ⟨⟨_,lhs⟩,⟨_,rhs⟩⟩ := readableInt typed here hit
  obtain ⟨ax,ay,home⟩ := Renderer.operands c.inputs
  obtain ⟨a,ha,rfl,ea⟩ := integerArg live tx (.inl rfl) ax lhs
  obtain ⟨_,kind,rep⟩ := ty.source
  obtain ⟨b,hb,rfl,eb⟩ := integerArg live kind rep ay rhs
  obtain ⟨var,place,dsty⟩ := Option.map_eq_some'.mp target
  have address : var.place = c.args.dst := by simpa [rawHomes,homes,place] using home
  obtain ⟨old,cell,_⟩ := live _ _ place
  have writable : Writable store addr c.args.dst op.dst.rep := by
    exact ⟨old,by rw [←address,←dsty]; exact cell⟩
  have input : Reads store addr c.args op.src op.rightRep op.dst.rep a b := ⟨ea _,eb _,writable⟩
  obtain ⟨ran,after⟩ := afterInt (mem:=mem) (policy:=policy) typed here hit valid ha hb lhs rhs
  have done_ := block_correct (yes:=Vive.C.label yes) (no:=Vive.C.label no) c.selected same valid input
  rw [←Option.some.inj c.parsed] at done_
  refine ⟨a,b,ha,ran,after,done_,?_⟩
  cases h : Arithmetic.meaning op a b with
  | none => exact live
  | some n =>
    obtain ⟨r,repr,model⟩ := physical_return (Arithmetic.meaning_range valid h)
    have k : var.ty = (physical var.ty (integerValue op.dst (intWord n)) r).ty := by
      rw [dsty,model]
    have new := live.put apart place k repr
    simpa [Renderer.finish,written,Arithmetic.successor,dsty,model,address] using new

private theorem stored_plain (valid : Representable op.dst) (cmp : op.fn.compares → op.dst = .word)
    (ok : Arithmetic.meaning op a b = some n) :
    let ty := ScalarC.Plain.resultType op
    let v := integerValue op.dst (intWord n)
    ∃ r, representation v = some r ∧ physical ty v r = ⟨ty,n⟩ := by
  simp only [ScalarC.Plain.resultType]
  split
  · rename_i h
    rw [cmp h]
    rcases Workers.boolean_result h ok with rfl | rfl
    all_goals exact ⟨_,rfl,rfl⟩
  · exact physical_return (Arithmetic.meaning_range valid ok)

theorem plain_step (typed : Typing.WellTyped p root notes)
    (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.scalar dst (.integer op x y)) yes no))
    (live : Space vars addr store slots) (apart : Separate (homes vars) addr dst)
    (types : ScalarC.Workers.PlainTypesAt vars op dst x y)
    (c : ScalarC.Plain.Certificate (rawHomes vars) op x y dst (Vive.C.label yes) (some block)) :
    ∃ n, let next := Arithmetic.successor ⟨q,pc,slots⟩ op.dst dst yes no (some n)
      let native := Plain.effect addr store c.args.dst (ScalarC.Plain.resultType op) (Vive.C.label yes) n
      advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next next [] mem) ∧
      AtPhysicalFrame p root notes next ∧ block.exec addr store = some native ∧
      Space vars addr native.store next.slots := by
  obtain ⟨valid,shape,cmp,target,tx,ty⟩ := types
  obtain ⟨⟨_,lhs⟩,⟨_,rhs⟩⟩ := readableInt typed here hit
  obtain ⟨ax,ay,home⟩ := Renderer.operands c.inputs
  obtain ⟨a,ha,rfl,ea⟩ := integerArg live tx (.inl rfl) ax lhs
  obtain ⟨_,kind,rep⟩ := ty.source
  obtain ⟨b,hb,rfl,eb⟩ := integerArg live kind rep ay rhs
  obtain ⟨var,place,dsty⟩ := Option.map_eq_some'.mp target
  have address : var.place = c.args.dst := by simpa [rawHomes,homes,place] using home
  obtain ⟨_,cell,_⟩ := live _ _ place
  rw [address,dsty] at cell
  have storage (h : op.fn.compares = false) : ScalarC.Plain.resultType op = .fixed op.dst.rep := by
    simp [ScalarC.Plain.resultType,h]
  obtain ⟨ran,after⟩ := afterInt (mem:=mem) (policy:=policy) typed here hit valid ha hb lhs rhs
  obtain ⟨n,h,exec⟩ := Plain.runs (yes:=Vive.C.label yes) c.selected shape storage (ea []) (eb []) cell
  rw [←Option.some.inj c.parsed] at exec
  rw [h] at ran after
  refine ⟨n,ran,after,exec,?_⟩
  obtain ⟨r,repr,model⟩ := stored_plain valid cmp h
  have k : var.ty = (physical var.ty (integerValue op.dst (intWord n)) r).ty := by rw [dsty,model]
  have new := live.put apart place k repr
  simpa [Plain.effect,Arithmetic.successor,dsty,model,address] using new

end ViveProofs.Renderer.Floating.Flow
