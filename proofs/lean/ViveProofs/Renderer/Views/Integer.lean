-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Tables
import ViveProofs.Renderer.Workers.Integer
import ViveProofs.Renderer.Plain.Evaluation

/-! Follow assignment conversion in both the C expression and the physical slot. -/
namespace ViveProofs.Renderer.Views.Integer
open Vive Vive.Core Reference Native.ViewC.Integer
open C.Scalar (Lookup Expr CType)
variable {src : IntRep} {get : Lookup} {v : UInt64} {op : IntOp}

theorem decoded (r : IntRep) (v : UInt64) : Arithmetic.InRange r (r.decode v) := by
  rw [Arithmetic.decode_eq]; exact Arithmetic.represent_range _ _

theorem canonical (r : IntRep) (v : UInt64) : r.canonical (r.canonical v) = r.canonical v := by
  simp only [IntRep.canonical,Arithmetic.decode_exact _ _ (decoded r v)]

theorem input (h : Eval get x ty v.toNat) (r : IntRep) :
    Eval get (.cast (.fixed r) x) (.fixed r) (r.decode v) := by
  simpa [Plain.representation,Arithmetic.decode_eq] using eval_cast h (.fixed r)

theorem bits (got : Eval get (.cast (.fixed src) x) (.fixed src) (src.decode v)) (dst : IntRep) :
    C.Views.value get (convert src dst x) = some (dst.canonical (src.canonical v)) := by
  rw [C.Views.value,eval_cast got (.fixed dst)]
  simp only [Option.map,C.Views.toWord,u64_convert]
  simp [Plain.representation,IntRep.canonical,Arithmetic.decode_encode]

theorem narrow (v : UInt64) :
    (IntRep.mk false .u32).canonical v = v.toUInt32.toUInt64 := by
  have eq : (IntRep.mk false .u32).decode v = (v.toUInt32.toUInt64.toNat:Int) := by
    simp [IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits,UInt64.toNat_toUInt32]
  rw [IntRep.canonical,eq,intWord_nat]

private theorem tests {d : IntDomain} (hx : Eval get x (.fixed d.rep) a) (ha : Arithmetic.InRange d.rep a)
    (lo : d.rep.lower ≤ d.lo) (hi : d.hi ≤ d.rep.upper) (nonempty : d.lo ≤ d.hi)
    (code : Native.Integer.boundChecks true Expr.orElse (Native.ScalarC.boundTests d x) = [pred]) :
    C.Views.test get pred = some (!d.contains a) := by
  have low := eval_lower hx ha (show Arithmetic.InRange d.rep d.lo from ⟨lo,by omega⟩)
  have high := eval_upper hx ha (show Arithmetic.InRange d.rep d.hi from ⟨by omega,hi⟩)
  have both := eval_or low high
  unfold Arithmetic.InRange at ha
  simp only [Native.ScalarC.boundTests,if_neg (show ¬d.hi < d.lo by omega),
    Native.Integer.lowerTest?,Native.Integer.upperTest?,beq_iff_eq] at code
  by_cases lower : d.lo = d.rep.lower <;> by_cases upper : d.hi = d.rep.upper <;>
    simp only [lower,upper,↓reduceIte,Option.map,Option.toList,List.nil_append,List.cons_append,
      Native.Integer.boundChecks,List.cons.injEq,reduceCtorEq,and_true] at code
  all_goals first | contradiction | rw [←code]
  all_goals first | rw [condition low] | rw [condition high] | rw [condition both]
  all_goals by_cases l : a < d.lo <;> by_cases h : d.hi < a <;> simp [IntDomain.contains,l,h] <;> omega

theorem check (hx : Eval get (.cast (.fixed op.src) x) (.fixed op.src) (op.src.decode v))
    (nonempty : (domain op).lo ≤ (domain op).hi) (code : interval op x = [pred]) :
    C.Views.test get pred = some (!op.dst.contains (op.src.decode v)) := by
  have ha := decoded op.src v
  have h := tests (d:=domain op) hx ha (Int.le_max_left _ _) (Int.min_le_left _ _) nonempty code
  unfold Arithmetic.InRange at ha
  have lo : max op.src.lower op.dst.lo ≤ op.src.decode v ↔ op.dst.lo ≤ op.src.decode v := by omega
  have hi : op.src.decode v ≤ min op.src.upper op.dst.hi ↔ op.src.decode v ≤ op.dst.hi := by omega
  simpa only [IntDomain.contains,domain,Native.Integer.CheckedPlan.sourceDomain,lo,hi] using h

theorem octet (v : UInt64) :
    IntDomain.octet.rep.canonical v = v.toUInt8.toUInt64 := by
  have eq : IntDomain.octet.rep.decode v = (v.toUInt8.toUInt64.toNat:Int) := by
    simp [IntRep.decode,IntRep.lower,IntRep.bits,IntDomain.octet,IntDomain.full,IR.WordWidth.bits,UInt64.toNat_toUInt8]
  rw [IntRep.canonical,eq,intWord_nat]

variable {s : Reference.Slots} {m : Memory} {vars : C.Views.Vars} {g : C.Views.Guarded}

def event (s : Reference.Slots) (m : Memory) (i : Nat) (d : IntDomain) : Option UInt64 → Effect
  | some v => ⟨true,s.set! i (some (integerValue d v)),m⟩
  | none => ⟨false,s,m⟩

theorem execute (ran : runOp policy s m (.scalar i (.integer op lhs rhs)) = .ok out) :
    ∃ u v, readInteger s lhs = .ok u ∧ readInteger s rhs = .ok v ∧ out = event s m i op.dst (op.eval u v) := by
  cases a : readInteger s lhs with
  | error => simp [runOp,scalarResult,bind,Except.bind,a] at ran
  | ok u =>
    cases b : readInteger s rhs with
    | error => simp [runOp,scalarResult,bind,Except.bind,a,b] at ran
    | ok v =>
      refine ⟨u,v,rfl,rfl,?_⟩
      cases hit : op.eval u v <;> simpa [runOp,scalarResult,bind,Except.bind,pure,Except.pure,a,b,hit,event] using ran.symm

private theorem evalInput (h : Storage vars.length m s c homes) [Named homes vars]
    (source : operand vars r a e) (read : readInteger s a = .ok x) :
    Eval (C.Views.lookup vars c) (.cast (.fixed r) e) (.fixed r) (r.decode x) := by
  unfold operand at source
  split at source
  · cases read; cases source
    exact input (eval_literal (word_range _)) r
  · rename_i i p
    rcases source with a | ⟨b,rep⟩
    · exact input (numberCell a (h.integerSlot read (Named.named _ (C.Views.named_number a)))) r
    obtain ⟨idx,num,flag⟩ := fixedSlot b
    have got := h.integerSlot read (Named.named _ (C.Views.named_index idx))
    have val : Eval (C.Views.lookup vars c) (.load (.outer p)) (.fixed r) (r.decode x) := by
      cases p with
      | field => cases idx
      | name | deref => simp [Eval,C.Scalar.Expr.eval,C.Views.lookup,num,flag,b,got,rep]
    exact eval_cast_eq val (decoded r x)
  · contradiction

private theorem write (h : Storage vars.length m s c homes)
    (dst : target vars r p i) (x : UInt64)
    (wide : C.Views.number? vars p = some i → C.Views.word32 vars i = false → r.canonical x = x) :
    i < vars.length ∧ C.Views.putWord vars c p x = some (c.set! i (some (.word (r.canonical x)))) := by
  have conv : C.Views.convert (C.Views.word32 vars i) (r.canonical x) = r.canonical x := by
    cases eq : C.Views.word32 vars i
    · rfl
    · rw [dst.2 eq]
      exact (narrow _).symm.trans (canonical _ _)
  rcases dst.1 with num | ⟨place,rep⟩
  · have room := number_bound num
    have val : C.Views.convert (C.Views.word32 vars i) x = r.canonical x := by
      cases enabled : C.Views.word32 vars i
      · exact (wide num enabled).symm
      · rw [dst.2 enabled]; exact (narrow _).symm
    exact ⟨room,by simp [C.Views.putWord,num,h.physical_bound room,guard,val]⟩
  obtain ⟨idx,num,flag⟩ := fixedSlot place
  have room := index_bound idx
  refine ⟨room,?_⟩
  simp only [C.Views.putWord,C.Views.scalar?,num,flag,place]
  simp [h.physical_bound room,guard,rep,canonical,conv]

private theorem holds (d : IntDomain) (x : UInt64) :
    Holds m (integerValue d (d.rep.canonical x)) (.word (d.rep.canonical x)) := by
  let k := d.rep.canonical x
  change Holds m (integerValue d k) (.word k)
  by_cases byte : d = IntDomain.octet
  · have fits : k.toUInt8.toUInt64 = k := by
      unfold k
      rw [byte,←octet,canonical]
    simpa [integerValue,byte,fits] using (Holds.octet (m:=m) (n:=k.toUInt8))
  simpa [integerValue,byte] using (Holds.word (m:=m) (x:=k))

theorem direct (h : Storage vars.length m s c homes) [Named homes vars]
    (fn : op.fn = .bits ∨ op.fn = .set) (src : operand vars op.src a e) (dst : target vars op.dst.rep p i)
    (ran : runOp policy s m (.scalar i (.integer op a b)) = .ok out) :
    Follows (.assign p (convert op.src op.dst.rep e) (C.label yes)) vars m c yes no out homes := by
  obtain ⟨x,y,read,_,rfl⟩ := execute ran
  let k := op.dst.rep.canonical (op.src.canonical x)
  have ok : op.eval x y = some k := by rcases fn with e | e <;> simp [IntOp.eval,k,e]
  have val := bits (evalInput h src read) op.dst.rep
  obtain ⟨room,put⟩ := write h dst k (by intros; apply canonical)
  rw [show op.dst.rep.canonical k = k from canonical _ _] at put
  have held := holds (m:=m) op.dst (op.src.canonical x)
  rw [ok,event]
  refine ⟨_,?_,h.updated room held,.assign _ _⟩
  simp [C.Views.Block.eval,val,put,k]

open Arithmetic in
private theorem pattern_read (r : IntRep) (v : UInt64) :
    pattern r (r.decode v) = pattern r v.toNat := by
  rw [decode_eq]
  simp only [pattern,represent]
  split <;> simp

open Arithmetic in
private theorem plainResult (op : IntOp) (same : op.src = op.dst.rep)
    (sel : Native.ScalarC.Plain.expression? op a b = some e) (x y : UInt64) :
    op.eval x y = (meaning op (op.src.decode x) (op.rightRep.decode y)).map (fun n => op.dst.rep.canonical (intWord n)) := by
  rcases op with ⟨fn,r,d⟩
  have count_ : y.toNat % d.rep.bits = (IntDomain.word.rep.decode y % (d.rep.bits : Int)).toNat := by
    have eq := shift_count d.rep (IntDomain.word.rep.decode y)
    rw [show intWord (IntDomain.word.rep.decode y) = y from IntRep.encode_decode64 false y] at eq
    exact eq
  have repl (n) := represent_id d.rep _ (represent_range d.rep n)
  have raw (v : UInt64) : intWord (Int.ofNat v.toNat) = v := by
    rw [show Int.ofNat v.toNat = IntDomain.word.rep.decode v from (IntDomain.decode_word v).symm]
    exact IntRep.encode_decode64 false v
  cases fn <;> simp [Native.ScalarC.Plain.expression?] at sel
  all_goals simp only at same
  all_goals subst r
  all_goals simp +decide [IntOp.eval,IntFn.checked,meaning,IntOp.rightRep,IntRep.canonical,
    decode_encode,repl,count_,pattern_read,-UInt64.toNat_and,-UInt64.toNat_or,-UInt64.toNat_xor]

  all_goals apply congrArg intWord
  all_goals rw [decode_eq]
  all_goals first
    | simpa only [raw] using represent_and d.rep (Int.ofNat x.toNat) (Int.ofNat y.toNat)
    | simpa only [raw] using represent_or d.rep (Int.ofNat x.toNat) (Int.ofNat y.toNat)
    | simpa only [raw] using represent_xor d.rep (Int.ofNat x.toNat) (Int.ofNat y.toNat)

private theorem stored (ok : Plain.Stores get e (.fixed r) n) :
    ∃ x, C.Views.value get e = some x ∧ r.canonical x = intWord n := by
  obtain ⟨v,read,cv⟩ := ok
  refine ⟨C.Views.toWord v, by simp [C.Views.value,read],?_⟩
  have bits : C.Views.toWord v = intWord v.val := by
    simp [C.Views.toWord,u64_convert]
  rw [bits,IntRep.canonical,Arithmetic.decode_encode,←Plain.representation,cv]

theorem plain (h : Storage vars.length m s c homes) [Named homes vars]
    (ok : Native.ViewC.Integer.Plain vars op a b i p l r e)
    (ran : runOp policy s m (.scalar i (.integer op a b)) = .ok out) :
    Follows (.assign p e (C.label yes)) vars m c yes no out homes := by
  obtain ⟨src,rhs,left,right,dst,size⟩ := ok
  obtain ⟨x,y,lhs,rhs_,rfl⟩ := execute ran
  obtain ⟨n,ok,calc_⟩ := Plain.evaluates rhs (.inr (.inr src)) (fun _ => rfl)
    (evalInput h left lhs) (evalInput h right rhs_)
  obtain ⟨raw,read,fit⟩ := stored calc_
  obtain ⟨room,put⟩ := write h dst raw (by
    intro num wide
    obtain small | word := size num
    · simp [wide] at small
    · rw [word]; exact IntRep.encode_decode64 false raw)
  rw [plainResult op src rhs,ok,Option.map,←fit,canonical,event]
  refine ⟨_,?_,h.updated room (holds op.dst raw),.assign _ _⟩
  simp [C.Views.Block.eval,read,put]

private theorem castResult (fn : op.fn = .cast) :
    op.eval x y = if op.dst.contains (op.src.decode x) then some (op.dst.rep.canonical (op.src.canonical x)) else none := by
  cases ok : op.dst.contains (op.src.decode x) <;> simp [IntOp.eval,fn,IntFn.checked,ok]

theorem targetSlot (dst : target vars r p i) : C.Views.scalar? vars p = some i := by
  rcases dst.1 with num | ⟨fixed,_⟩
  · simp [C.Views.scalar?,num]
  obtain ⟨_,num,flag⟩ := fixedSlot fixed
  simp [C.Views.scalar?,num,flag,fixed]

theorem guarded (h : Storage vars.length m s c homes) [Named homes vars]
    (fn : op.fn = .cast) (word : op.dst ≠ IntDomain.octet) (range : (domain op).lo ≤ (domain op).hi)
    (src : operand vars op.src a e) (dst : target vars op.dst.rep g.dst i)
    (pred : interval op e = [g.condition]) (rhs : g.expr = convert op.src op.dst.rep e)
    (ran : runOp policy s m (.scalar i (.integer op a b)) = .ok out) :
    Group.GuardResult vars s m c i (.guarded g) g.finish g.refusal out := by
  obtain ⟨x,y,read,_,rfl⟩ := execute ran
  have got := evalInput h src read
  have pass := check got range pred
  have val := bits got op.dst.rep
  rw [←rhs] at val
  rw [castResult fn]
  cases outcome : op.dst.contains (op.src.decode x)
  · apply Group.GuardResult.refuse
    simp [C.Views.Calculation.step,C.Views.Guarded.step,pass,outcome]
  · let k := op.dst.rep.canonical (op.src.canonical x)
    obtain ⟨_,put⟩ := write h dst k (by intros; apply canonical)
    rw [show op.dst.rep.canonical k = k from canonical _ _] at put
    have fit : C.Views.Fits vars i k := by
      intro low
      unfold k
      rw [dst.2 low,narrow,UInt32.toNat_toUInt64]
      exact UInt32.toNat_lt _
    simp only [↓reduceIte,event,integerValue,beq_iff_eq,word]
    apply Group.GuardResult.accept k fit
    simp [C.Views.Calculation.step,C.Views.Guarded.step,pass,outcome,val,put,k]

open C.Views.Scoped

private theorem dimensions (hit : vars[i]?.bind layout = some r) :
    r = if C.Views.word32 vars i then ⟨false,.u32⟩ else ⟨r.signed,.u64⟩ := by
  obtain ⟨v,seen,kind⟩ := Option.bind_eq_some.mp hit
  unfold layout at kind
  split at kind <;> cases w : v.word32 <;> simp_all [C.Views.word32]
  all_goals cases kind; rfl

private theorem imported (hit : vars[i]?.bind layout = some r) (fit : C.Views.Fits vars i x) :
    intWord (r.decode x) = x := by
  have shape := dimensions hit
  cases low : C.Views.word32 vars i <;> simp only [low,Bool.false_eq_true,↓reduceIte] at shape
  · rw [shape]; exact IntRep.encode_decode64 _ x
  · rw [shape,←IntRep.canonical,narrow]
    simpa [C.Views.convert,low] using fit.exact

private theorem published (hit : vars[i]?.bind layout = some r) (fit : Arithmetic.InRange r x) :
    C.Views.Fits vars i (intWord x) := by
  intro low
  have shape := dimensions hit
  simp only [low,↓reduceIte] at shape
  rw [shape] at fit
  have eq : (IntRep.mk false .u32).canonical (intWord x) = intWord x := by
    rw [IntRep.canonical,Arithmetic.decode_encode,Arithmetic.represent_id _ _ fit]
  rw [narrow] at eq
  rw [←eq,UInt32.toNat_toUInt64]
  exact UInt32.toNat_lt _

private theorem restored (norm : C.Views.Normalized vars c) :
    C.Scalar.restore number c (project vars c) = c := by
  apply C.Scalar.restored
  intro i h
  unfold project
  cases hit : vars[i]?.bind layout with
  | none => rfl
  | some r =>
    simp only [bind,Option.bind,pure,Option.pure_def,C.Scalar.external,C.Views.readWord,getElem?_pos c i h]
    cases cell : c[i] with
    | none => rfl
    | some v =>
      cases v <;> try rfl
      rename_i n
      have fit := norm (show c[i]? = some (some (.word n)) by simp [h,cell])
      simp [number,imported hit fit]

private theorem located (hit : Located vars r i p) :
    project vars c (C.Views.Scoped.address vars p) = some ⟨.fixed r,(C.Views.readWord c i).map r.decode,true⟩ := by
  simp [C.Views.Scoped.address,hit.1,project,hit.2]

private theorem atEntry (h : Storage vars.length m s c homes) [Named homes vars]
    (norm : C.Views.Normalized vars c) (src : fromSlot vars r a e) (read : readInteger s a = .ok x) :
    x = intWord (r.decode x) ∧
      Eval ((initial (project vars c) dst).lookup (C.Views.Scoped.address vars)) (.cast (.fixed r) e) (.fixed r) (r.decode x) := by
  unfold fromSlot at src
  split at src
  · cases read
    rw [src.1]
    exact ⟨src.2.symm,input (eval_literal (word_range _)) r⟩
  · rename_i i p
    have got := h.integerSlot read (Named.named _ (C.Views.named_index src.1))
    refine ⟨(imported src.2 (norm.read got)).symm,eval_cast_eq (src:=.fixed r) ?_ (decoded r x)⟩
    simp [Eval,C.Scalar.Expr.eval,C.Scalar.State.lookup,C.Scalar.State.enter,initial,located src,got]
  · contradiction

theorem checkedFragment {op : IntOp} {args : Native.ScalarC.Operands} {body : C.Views.Scoped.Body}
    (h : Storage vars.length m s c homes) [Named homes vars]
    (norm : C.Views.Normalized vars c) (full : TypedSlots vars op a b i args) (same : op.fn == .cast ∨ op.src = op.dst.rep)
    (sel : Native.Integer.checkedPlan? op = some p) (code : body.code = Native.ScalarC.block p args body.code.next body.refusal)
    (ran : runOp policy s m (.scalar i (.integer op a b)) = .ok out) :
    Group.GuardResult vars s m c i (.checked body) body.code.next body.refusal out := by
  have read {e arg r} (input : fromSlot vars r arg e) (v) (got : readInteger s arg = .ok v) :
      ∃ a, v = intWord a ∧ Arithmetic.InRange r a ∧
        Eval ((initial (project vars c) op.dst.rep).lookup (C.Views.Scoped.address vars)) (.cast (.fixed r) e) (.fixed r) a := by
    obtain ⟨eq,expr⟩ := atEntry (dst:=op.dst.rep) h norm input got
    exact ⟨_,eq,decoded _ _,expr⟩
  obtain ⟨x,y,rfl,left,right⟩ := resolveInteger full.2.2.2 ran (read full.1) (read full.2.1)
  have dst := full.2.2.1
  have input : Reads (project vars c) (C.Views.Scoped.address vars) args op.src op.rightRep op.dst.rep x y :=
    ⟨left,right,_,located dst⟩
  have result := block_correct (yes:=body.code.next) (no:=body.refusal) sel (commonType same) full.2.2.2 input
  rw [←code] at result
  have wide : op.dst ≠ IntDomain.octet := by
    intro eq
    have ok := dimensions dst.2
    rw [eq] at ok
    split at ok <;> contradiction
  cases got : Arithmetic.meaning op x y with
  | none =>
    apply Group.GuardResult.refuse
    simp [C.Views.Calculation.step,fragment,result,got,finish,restored norm]
  | some n =>
    simp only [resultOf,integerValue,beq_iff_eq,if_neg wide]
    apply Group.GuardResult.accept _ (published dst.2 (Arithmetic.meaning_range full.2.2.2 got))
    simp [C.Views.Calculation.step,fragment,result,got,finish,written,C.Views.Scoped.address,dst.1,C.Scalar.inserted,restored norm,number]

end ViveProofs.Renderer.Views.Integer
