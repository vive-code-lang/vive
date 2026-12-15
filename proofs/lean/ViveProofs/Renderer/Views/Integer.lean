-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Tables
import ViveProofs.Renderer.Plain.Residues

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
    ∃ u v, readInteger s lhs = .ok u ∧ out = event s m i op.dst (op.eval u v) := by
  cases a : readInteger s lhs with
  | error => simp [runOp,scalarResult,bind,Except.bind,a] at ran
  | ok u =>
    cases b : readInteger s rhs with
    | error => simp [runOp,scalarResult,bind,Except.bind,a,b] at ran
    | ok v =>
      refine ⟨u,v,rfl,?_⟩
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
    (dst : target vars r p i) (x : UInt64) :
    i < vars.length ∧ C.Views.putWord vars c p (r.canonical x) = some (c.set! i (some (.word (r.canonical x)))) := by
  have conv : C.Views.convert (C.Views.word32 vars i) (r.canonical x) = r.canonical x := by
    cases eq : C.Views.word32 vars i
    · rfl
    · rw [dst.2 eq]
      exact (narrow _).symm.trans (canonical _ _)
  rcases dst.1 with num | ⟨place,rep⟩
  · have room := number_bound num
    exact ⟨room,by simp [C.Views.putWord,num,h.physical_bound room,guard,conv]⟩
  obtain ⟨idx,num,flag⟩ := fixedSlot place
  have room := index_bound idx
  refine ⟨room,?_⟩
  simp only [C.Views.putWord,C.Views.scalar?,num,flag,place]
  simp [h.physical_bound room,guard,rep,canonical,conv]

theorem direct (h : Storage vars.length m s c homes) [Named homes vars]
    (fn : op.fn = .bits ∨ op.fn = .set) (src : operand vars op.src a e) (dst : target vars op.dst.rep p i)
    (ran : runOp policy s m (.scalar i (.integer op a b)) = .ok out) :
    Follows (.assign p (convert op.src op.dst.rep e) (C.label yes)) vars m c yes no out homes := by
  obtain ⟨x,y,read,rfl⟩ := execute ran
  let k := op.dst.rep.canonical (op.src.canonical x)
  have ok : op.eval x y = some k := by rcases fn with e | e <;> simp [IntOp.eval,k,e]
  have val := bits (evalInput h src read) op.dst.rep
  obtain ⟨room,put⟩ := write h dst (op.src.canonical x)
  have held : Holds m (integerValue op.dst k) (.word k) := by
    by_cases byte : op.dst = IntDomain.octet
    · have fits : k.toUInt8.toUInt64 = k := by
        unfold k
        rw [byte,←octet,canonical]
      simpa [integerValue,byte,fits] using (Holds.octet (m:=m) (n:=k.toUInt8))
    simpa [integerValue,byte] using (Holds.word (m:=m) (x:=k))
  rw [ok,event]
  refine ⟨_,?_,h.updated room held,.assign _ _⟩
  simp [C.Views.Block.eval,val,put,k]

private theorem castResult (fn : op.fn = .cast) :
    op.eval x y = if op.dst.contains (op.src.decode x) then some (op.dst.rep.canonical (op.src.canonical x)) else none := by
  cases ok : op.dst.contains (op.src.decode x) <;> simp [IntOp.eval,fn,IntFn.checked,ok]

theorem guarded (h : Storage vars.length m s c homes) [Named homes vars]
    (fn : op.fn = .cast) (word : op.dst.rep = IntDomain.word.rep) (range : (domain op).lo ≤ (domain op).hi)
    (src : operand vars op.src a e) (dst : C.Views.word? vars g.dst = some i)
    (pred : interval op e = [g.condition]) (rhs : g.expr = convert op.src op.dst.rep e)
    (ran : runOp policy s m (.scalar i (.integer op a b)) = .ok out) :
    Group.GuardResult vars s m c i g out := by
  obtain ⟨x,y,read,rfl⟩ := execute ran
  have got := evalInput h src read
  have pass := check got range pred
  have val := bits got op.dst.rep
  rw [←rhs] at val
  have wide : op.dst ≠ IntDomain.octet := by intro eq; rw [eq] at word; cases word
  rw [castResult fn]
  cases outcome : op.dst.contains (op.src.decode x)
  · apply Group.GuardResult.refuse
    simp [C.Views.Guarded.step,pass,outcome]
  · simp only [↓reduceIte,event,integerValue,beq_iff_eq,wide]
    apply Group.GuardResult.accept
    simp [C.Views.Guarded.step,pass,outcome,val,h.target dst]

end ViveProofs.Renderer.Views.Integer
