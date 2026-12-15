-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Values
import Vive.Core.Reference.ObjectCodec.Numbers
import ViveProofs.ABI.Mapped.Bodies.Frames
import ViveProofs.ABI.Mapped.Bodies.Retention
import ViveProofs.Renderer.Plain.Evaluation
import ViveProofs.Arithmetic.Evaluation
import ViveProofs.Renderer.Workers.WordStorage

/-! The scalar integer proofs use the declared integer cells in a mapped
frame. Each arithmetic refusal leaves every caller cell intact. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native Native.MappedC Native.MappedC.Bodies Reference Vive.C.Mapped
variable {schema : Schema} {space : Body.Space} {mem : Memory} {r : Row} {c : Body.Cells} {s : Slots}

theorem located {vs : Body.Vars} (var : destination vs i = some v) :
    v.ty = .u64 ∧ vs.address v.place = i ∧ vs.type? i = some .word := by
  obtain ⟨src,find_,hit⟩ := Option.bind_eq_some.mp var
  split at hit <;> try contradiction
  rename_i h
  cases Option.some.inj hit
  exact ⟨rfl,by change vs.address src.place = i; simp [Body.Vars.address,h.2],
    by simp [Body.Vars.type?,find_,h.1]⟩

theorem operand (current : Holds schema space mem r c s) (live : hasWord r x)
    (link : (homes vs).arg x = some term) (read : readArg s x = .ok w) :
    Renderer.Workers.WordVal ((Vive.C.Scalar.State.mk (Body.physical vs c) temps).lookup vs.address) term w := by
  obtain ⟨_,got,same⟩ := current.word live
  cases Except.ok.inj (same.symm.trans read)
  cases x with
  | lit a =>
    cases read
    cases Option.some.inj link
    exact Renderer.eval_literal (Renderer.word_range _)
  | reg i =>
    cases find_ : destination vs i with
    | none => simp [homes,home,Native.ScalarC.Homes.arg,find_] at link
    | some var =>
      simp [homes,home,Native.ScalarC.Homes.arg,find_] at link
      subst term
      change c i = _ at got
      obtain ⟨_,address,ty⟩ := located find_
      simp [Renderer.Workers.WordVal,Renderer.Eval,Vive.C.Scalar.Expr.eval,Vive.C.Scalar.State.lookup,
        address,Body.physical,ty,got,Body.payload]

theorem represented {d : IntDomain} (fit : Arithmetic.InRange d.rep n) :
    Rep schema space mem (.integer d) (some (.word (intWord n))) (some (integerValue d (intWord n))) := by
  by_cases byte : d = .octet
  · subst d
    change 0 ≤ n ∧ n ≤ 255 at fit
    simpa [Logical.integer,integerValue,ObjectCodec.octet n fit.1 (by omega)] using
      (Rep.octet (s := schema) (m := space) (h := mem) (intWord n).toUInt8)
  · simp only [Logical.integer,integerValue,beq_iff_eq,if_neg byte]
    split <;> first | exact .word | exact .fixed fit

private theorem integer_located (found : integerHome vs i = some place) : vs.address place = i := by
  obtain ⟨v,_,next⟩ := Option.bind_eq_some.mp found
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some.mp next
  cases Option.some.inj eq
  simp [guard] at ok
  simp [Body.Vars.address,ok]

private theorem scalar_read (h : Holds schema space mem r c s) (live : hasInteger vs r k (.reg i)) :
    ∃ n, Arithmetic.InRange k n ∧ c i = some (.word (intWord n)) ∧ readInteger s (.reg i) = .ok (intWord n) := by
  rcases live.2 with ⟨rfl,word⟩ | ⟨rfl,byte⟩ | fixed
  · obtain ⟨_,_,phys,ref,rep⟩ := h.get word
    cases rep with
    | @word w =>
      refine ⟨w.toNat,Renderer.word_range _,?_,?_⟩
      · rwa [Renderer.intWord_nat]
      · simp [readInteger,ref,Renderer.intWord_nat,bind,Except.bind,pure,Except.pure]
  · obtain ⟨_,_,phys,ref,rep⟩ := h.get byte
    cases rep with
    | octet b =>
      refine ⟨b.toNat,IntDomain.octet_bounds b,?_,?_⟩
      · rwa [intWord_octet]
      · simp [readInteger,ref,intWord_octet,bind,Except.bind,pure,Except.pure]
  · obtain ⟨_,_,phys,ref,rep⟩ := h.get fixed
    cases rep with
    | fixed fit => exact ⟨_,fit,phys,by simp [readInteger,ref,bind,Except.bind,pure,Except.pure]⟩

private theorem integer_operand (h : Holds schema space mem r c s) (live : hasInteger vs r k x)
    (link : (integerHomes vs).arg x = some lhs) :
    ∃ n, readInteger s x = .ok (intWord n) ∧
      Renderer.Eval ((Vive.C.Scalar.State.enter temps (Body.physical vs c)).lookup vs.address)
        (.cast (.fixed k) lhs) (.fixed k) n := by
  cases x with
  | lit w =>
    cases Option.some.inj link
    have fit : Arithmetic.InRange k (k.decode w) := by rw [Arithmetic.decode_eq]; exact Arithmetic.represent_range ..
    refine ⟨k.decode w,by rw [show intWord (k.decode w) = w from live]; rfl,?_⟩
    exact Renderer.cast_bits (Renderer.eval_literal (Renderer.word_range w)) ((Renderer.intWord_nat w).trans live.symm) fit
  | reg i =>
    obtain ⟨n,fit,held,read⟩ := scalar_read h live
    obtain ⟨p,find_,same⟩ := Option.bind_eq_some.mp link
    cases Option.some.inj same
    have at_ := integer_located find_
    obtain ⟨v,cell,bits⟩ : ∃ v, Body.physical vs c i = some ⟨.fixed k,some v,true⟩ ∧ intWord v = intWord n := by
      by_cases word : k = IntDomain.word.rep
      · subst k
        refine ⟨(intWord n).toNat,?_,Renderer.intWord_nat _⟩
        simp [Body.physical,live.1,Body.CType.integer,held,Body.payload]; rfl
      · exact ⟨_,by simp [Body.physical,live.1,Body.CType.integer,word,held,Body.fixedPayload],IntRep.encode_decode64 k.signed _⟩
    refine ⟨n,read,Renderer.cast_bits (t := .fixed k) ?_ bits fit⟩
    simp [Renderer.Eval,Vive.C.Scalar.Expr.eval,Vive.C.Scalar.State.lookup,Vive.C.Scalar.State.enter,at_,cell,integerHomes]

private theorem integer_run {op : IntOp} (h : Holds schema space mem r c s)
    (input : IntegerInputs vs r op x y)
    (hx : (integerHomes vs).arg x = some lhs) (hy : (integerHomes vs).arg y = some rhs) :
    let get := (Vive.C.Scalar.State.enter temps (Body.physical vs c)).lookup vs.address
    ∃ a b, Renderer.Eval get (.cast (.fixed op.src) lhs) (.fixed op.src) a ∧
      Renderer.Eval get (.cast (.fixed op.rightRep) rhs) (.fixed op.rightRep) b ∧
      runOp policy s mem (.scalar d (.integer op x y)) = .ok (match Arithmetic.meaning op a b with
        | some n => ⟨true,s.set! d (some (integerValue op.dst (intWord n))),mem⟩
        | none => ⟨false,s,mem⟩) := by
  obtain ⟨a,readX,rx⟩ := integer_operand (temps := temps) h input.2.1 hx
  obtain ⟨b,readY,ry⟩ := integer_operand (temps := temps) h input.2.2 hy
  refine ⟨a,b,rx,ry,?_⟩
  have calc_ := Arithmetic.eval_eq op a b input.1 (Renderer.cast_range rx) (Renderer.cast_range ry)
  cases ans : Arithmetic.meaning op a b <;>
    simp [runOp,scalarResult,readX,readY,calc_,ans,bind,Except.bind,pure,Except.pure]

theorem plain_run {op : IntOp} (h : Holds schema space mem r c s)
    (input : PlainInputs vs r op x y) (sel : plain vs op x y = some rhs) :
    ∃ v, rhs.eval (Body.values vs c) = some v ∧ runOp policy s mem (.scalar d (.integer op x y)) =
      .ok ⟨true,s.set! d (some (integerValue op.dst (intWord ((ScalarC.Plain.resultType op).convert v.val)))),mem⟩ := by
  obtain ⟨_,hx,expr⟩ := Option.bind_eq_some.mp sel
  obtain ⟨_,hy,term⟩ := Option.bind_eq_some.mp expr
  obtain ⟨a,b,rx,ry,ran⟩ := integer_run (temps := []) (d := d) (policy := policy) h input.1 hx hy
  have dest (cond : op.fn.compares = false) : ScalarC.Plain.resultType op = .fixed op.dst.rep := by
    simp [ScalarC.Plain.resultType,cond]
  obtain ⟨n,meaning,v,ev,convert⟩ := Renderer.Plain.evaluates term input.2.1 dest rx ry
  exact ⟨v,ev,by simpa [meaning,convert] using ran⟩

theorem assigned (k : IntRep) (read : rhs.eval (Body.values vs c) = some v) :
    (Body.Expr.assigned (.integer k) rhs).eval space c vs =
      some (.word (intWord ((Vive.C.Scalar.CType.fixed k).convert v.val))) := by
  by_cases word : k = IntDomain.word.rep
  · subst k
    simp only [Body.CType.integer,beq_self_eq_true,ite_true,Body.Expr.assigned,Body.Expr.eval,read]
    change some (Body.Datum.word (intWord v.val)) = some (.word (intWord (Vive.C.Scalar.CType.u64.convert v.val)))
    rw [Renderer.u64_convert,Renderer.intWord_nat]
  · simp [Body.CType.integer,word,Body.Expr.assigned,Body.Expr.eval,Vive.C.Scalar.Expr.eval,Vive.C.Scalar.converted,read]

theorem checked_step {w : Context} (size : s.size = w.proc.decl.slots.length) (h : Holds schema space mem r c s)
    (input : CheckedInputs w.worker.vars r d op x y) (room : w.valid d (.integer op.dst))
    (yes : w.next ok (emit r d (.integer op.dst))) (no : w.next fail r)
    (cert : ScalarC.Certificate (integerHomes w.worker.vars) op x y d (Vive.C.label ok) (Vive.C.label fail) (some frag)) :
    ∃ flag next cells,
      runOp policy s mem (.scalar d (.integer op x y)) = .ok ⟨flag,next,mem⟩ ∧
      (Body.Block.fragment frag).execute space c w.worker.vars = some ⟨Vive.C.label (if flag then ok else fail),cells⟩ ∧
      w.active (if flag then ok else fail) ∧ next.size = w.proc.decl.slots.length ∧
      Holds schema space mem (w.row (if flag then ok else fail)) cells next := by
  let vs : Body.Vars := w.worker.vars
  obtain ⟨hx,hy,place⟩ := Renderer.operands cert.inputs
  obtain ⟨a,b,rx,ry,ran⟩ := integer_run (temps := [.fixed op.dst.rep]) (d := d) (policy := policy) h input.1 hx hy
  have addr : Body.Vars.address w.worker.vars cert.args.dst = d := integer_located place
  have slot : Renderer.Writable (Body.physical vs c) vs.address cert.args.dst op.dst.rep := by
    by_cases word : op.dst.rep = IntDomain.word.rep
    · refine ⟨(c d).bind Body.payload,?_⟩
      simp [vs,Body.physical,addr,input.2.2,Body.CType.integer,word]; rfl
    · refine ⟨(c d).bind (Body.fixedPayload op.dst.rep),?_⟩
      simp [vs,Body.physical,addr,input.2.2,Body.CType.integer,word]
  have actual := Renderer.block_correct (yes := Vive.C.label ok) (no := Vive.C.label fail)
    cert.selected input.2.1 input.1.1 ⟨rx,ry,slot⟩
  rw [←Option.some.inj cert.parsed] at actual
  cases result : Arithmetic.meaning op a b with
  | none =>
    refine ⟨false,s,c,by simpa [result] using ran,?_,no.1,size,h.restrict no.2⟩
    simp [Body.Block.execute,actual,Renderer.finish,result,Body.recovered]
  | some value =>
    refine ⟨true,_,_,by simpa [result] using ran,?_,yes.1,by simpa using size,
      Holds.restrict (h.overwrite (size ▸ room.1) (represented (Arithmetic.meaning_range input.1.1 result))) yes.2⟩
    simp [Body.Block.execute,actual,Renderer.finish,result,Renderer.written,addr,Body.recover_write,Body.recovered]

end ViveProofs.ABI.Mapped.Bodies
