-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes
import Vive.Core.Check.Integer
import Vive.Core.Typing.Traversal
import Vive.Core.IR.Integer.Encoding

/-! An integer operation records its destination domain and the
    representation determined by the first register or the target.
    Literal operands round-trip through the stored representation. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem domain (ok : integerDomain t = .ok rep) : t.intDomain? = some rep := by
  unfold integerDomain at ok
  cases eq : t.intDomain? <;> rw [eq] at ok
  · contradiction
  cases Except.ok.inj ok
  rfl

private theorem target (m : Matched d g) (ok : integerTarget d fn i = .ok dst) :
    if fn.compares then g.ty i = .boolean ∧ dst = .word else (g.ty i).intDomain? = some dst := by
  unfold integerTarget at ok
  split at ok <;> simp_all only [↓reduceIte]
  · obtain ⟨_,ty,eq⟩ := bind_ok ok
    exact ⟨m.expected ty,(Except.ok.inj eq).symm⟩
  split at ok <;> try contradiction
  rw [←m.ty]
  exact domain ok

private def separate (fn : IntFn) := fn.compares || fn == .cast || fn == .bits

private theorem selected (ok : integerSource d fn dst names_ = .ok t) :
    if separate fn then ∃ n ∈ names_, (d.integerRegister? n).isSome else dst = t := by
  unfold integerSource at ok
  unfold separate
  split at ok <;> simp_all only [↓reduceIte]
  · split at ok <;> try contradiction
    rename_i i hit
    obtain ⟨n,mem,found⟩ := List.exists_of_findSome?_eq_some hit
    exact ⟨n,mem,by simp [found]⟩
  exact Except.ok.inj ok

private def register (a : Arg) := a matches .reg _

private theorem operand (m : Matched d g) (ok : integerOperand d ty src flag n = .ok a) :
    g.intArg ty src flag a ∧ ((d.integerRegister? n).isSome → register a) := by
  unfold integerOperand at ok
  obtain ⟨literal,hit,ok⟩ := bind_ok ok
  cases literal
  · simp only [pure_bind] at ok
    obtain ⟨i,typed_,eq⟩ := bind_ok ok
    cases Except.ok.inj eq
    exact ⟨m.typed typed_,fun _ => rfl⟩
  rename_i value
  simp only at ok
  split at ok <;> try contradiction
  rename_i valid
  cases Except.ok.inj ok
  simp only [Bool.and_eq_true,Bool.or_eq_true] at valid
  have range : src.rep.lower ≤ value ∧ value ≤ src.rep.upper := by simpa [IntDomain.contains,IntDomain.full] using valid.1
  constructor
  · simp only [Typing.Env.intArg,IntRep.decode_intWord _ _ range,true_and]
    exact fun on => valid.2.resolve_left (by simp [on])
  cases eq : d.index n <;> simp [integerRegister?,hit,eq,guard,Except.toOption,Option.bind]

private theorem relax {g : Typing.Env} (ok : g.intArg t src b a) : g.intArg t src false a := by
  cases a <;> simp_all [Typing.Env.intArg]

private def tailArg (g : Typing.Env) (t : Ty) (src : IntDomain) (fn : IntFn) (b : Arg) :=
  (fn.unary ∧ b = .lit 0) ∨ (!fn.unary ∧ g.intArg t src false b)

private def hasOrigin (fn : IntFn) (dst t : Ty) (a b : Arg) :=
  if separate fn then register a ∨ register b else dst = t

private theorem positions (m : Matched d g) {fn : IntFn} (choose : integerSource d fn dst inputs = .ok t)
    (size : inputs.length = if fn.unary then 1 else 2)
    (ok : inputs.mapM (integerOperand d t src (fn == .set)) = .ok actual) :
    let a := actual.head!
    let b := actual[1]?.getD (.lit 0)
    g.intArg t src (fn == .set) a ∧ tailArg g t src fn b ∧ hasOrigin fn dst t a b := by
  have origin := selected choose
  cases unary : fn.unary <;> simp only [unary,Bool.false_eq_true,↓reduceIte] at size
  · have two : ∃ x y, inputs = [x,y] := by
      cases inputs <;> try contradiction
      rename_i first rest
      have := List.length_eq_one_iff.mp (Nat.succ.inj size)
      obtain ⟨v,rfl⟩ := this
      exact ⟨first,v,rfl⟩
    obtain ⟨x,y,rfl⟩ := two
    simp only [List.mapM_cons,List.mapM_nil,bind_assoc,pure_bind] at ok
    obtain ⟨a,hx,ok⟩ := bind_ok ok
    obtain ⟨b,hy,done⟩ := bind_ok ok
    cases Except.ok.inj done
    obtain ⟨x_,left⟩ := operand m hx
    obtain ⟨y_,right⟩ := operand m hy
    refine ⟨x_,.inr ⟨by simp [unary],relax y_⟩,?_⟩
    unfold hasOrigin
    split at origin <;> simp_all only [Bool.false_eq_true,↓reduceIte]
    obtain ⟨n,mem,slot⟩ := origin
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (left slot)
    cases List.mem_singleton.mp mem
    exact .inr (right slot)
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp size
  simp only [List.mapM_cons,List.mapM_nil,pure_bind] at ok
  obtain ⟨a,hx,done⟩ := bind_ok ok
  cases Except.ok.inj done
  obtain ⟨x_,left⟩ := operand m hx
  refine ⟨x_,.inl ⟨unary,rfl⟩,?_⟩
  unfold hasOrigin
  split at origin <;> simp_all only [Bool.false_eq_true,↓reduceIte]
  obtain ⟨n,mem,slot⟩ := origin
  cases List.mem_singleton.mp mem
  exact .inl (left slot)

private def detected (g : Typing.Env) (dst : Ty) (fn : IntFn) (a b : Arg) :=
  if separate fn then match a,b with
    | .reg x,_ | _,.reg x => some (g.ty x)
    | _,_ => none
  else some dst

private theorem detect (origin : hasOrigin fn dst t a b) (left : g.intArg t src assign a)
    (right : tailArg g t src fn b) : detected g dst fn a b = some t := by
  unfold detected hasOrigin at *
  split at origin
  · cases a <;> cases b <;> simp_all [register,tailArg,Typing.Env.intArg]
  simp [*]

open Typing.Traversal (registers)

private theorem operands_eq (a b : Arg) :
    Typing.operands (.scalar i (.integer j a b)) = ([(IR.Role.write,i)],registers b ++ registers a) := by
  cases a <;> cases b <;> rfl

private theorem validArg {g : Typing.Env} (arg : g.intArg ty src assign a) (mem : i ∈ registers a) :
    i < g.slots.size := by
  cases a
  · contradiction
  cases List.mem_singleton.mp mem
  exact arg.1

private theorem valid {g : Typing.Env} (dst : i < g.slots.size) (shape : Typing.Scalar g (g.ty i) (.integer j a b)) :
    Typing.HasOperands g (.scalar i (.integer j a b)) := by
  refine ⟨shape,?_⟩
  rw [operands_eq]
  refine ⟨by simpa using dst,?_⟩
  obtain ⟨_,_,_,_,_,_,_,x,y⟩ := shape
  intro k has
  refine ⟨?_,.inl rfl⟩
  rcases List.mem_append.mp has with second | first
  · rcases y with ⟨_,rfl⟩ | alt
    · contradiction
    exact validArg alt.2 second
  exact validArg x first

theorem Matched.integers (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveInteger d fn dst inputs) := by
  unfold Ensures
  intro op ok
  unfold resolveInteger at ok
  obtain ⟨i,hit,ok⟩ := bind_ok ok
  obtain ⟨rep,refined,ok⟩ := bind_ok ok
  by_cases size : (inputs.length == (if fn.unary then 1 else 2)) = true <;>
    simp only [size,↓reduceIte,pure_bind,Bool.false_eq_true] at ok <;> try contradiction
  obtain ⟨t,choice,ok⟩ := bind_ok ok
  obtain ⟨src,read,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  rename_i enabled
  obtain ⟨actual,typed_,eq⟩ := bind_ok ok
  cases Except.ok.inj eq
  have count : inputs.length = (if fn.unary then 1 else 2) := eq_of_beq size
  have allowed : fn.checked ∨ fn == .set ∨ rep.unrestricted := by simpa [or_assoc] using enabled
  obtain ⟨a,b,origin⟩ := positions m choice count typed_
  rw [m.ty] at origin
  apply valid (m.bound hit)
  exact ⟨target m refined,allowed,t,detect origin a b,src,domain read,rfl,a,b⟩

private theorem openArgs {names_ : List String} (m : Matched d g) (ok : names_.mapM (openOperand d t) = .ok args) :
    args.length = names_.length ∧ (∀ i ∈ OpenArg.reads args, Typed g i t) ∧
    (OpenArg.reads args = [] → ∀ n ∈ names_, d.integerRegister? n = none) := by
  induction names_ generalizing args with
  | nil =>
    cases Except.ok.inj ok
    simp [OpenArg.reads]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨a,first,ok⟩ := bind_ok ok
    obtain ⟨rest,tail,eq⟩ := bind_ok ok
    cases Except.ok.inj eq
    obtain ⟨count,items,missing⟩ := ih tail
    unfold openOperand at first
    obtain ⟨value,lit,first⟩ := bind_ok first
    cases value <;> simp only [pure_bind] at first
    · obtain ⟨j,typed_,eq⟩ := bind_ok first
      cases Except.ok.inj eq
      exact ⟨congrArg Nat.succ count,List.forall_mem_cons.mpr ⟨m.typed typed_,items⟩,by simp [OpenArg.reads,OpenArg.reg?]⟩
    cases Except.ok.inj first
    refine ⟨congrArg Nat.succ count,items,fun h => List.forall_mem_cons.mpr ⟨?_,missing h⟩⟩
    cases eq : d.index x <;> simp [integerRegister?,lit,eq,guard,Except.toOption,Option.bind]

private theorem boundShape (hit : integerEndpoint? d fn t names_ = some upper) :
    names_.length = 1 ∧ ∀ n ∈ names_, d.integerRegister? n = none := by
  unfold integerEndpoint? at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i free
  simp [Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp free).2]

private theorem openShape (m : Matched d g) (ok : openInputs d fn t names_ = .ok args) :
    args.length = names_.length ∧ (∀ i ∈ OpenArg.reads args, Typed g i t) ∧
    (OpenArg.reads args = [] → ∀ n ∈ names_, d.integerRegister? n = none) := by
  cases hit : integerEndpoint? d fn t names_ <;> simp only [openInputs,hit,pure_bind] at ok
  · exact openArgs m ok
  cases Except.ok.inj ok
  obtain ⟨size,miss⟩ := boundShape hit
  simpa [size,OpenArg.reads,OpenArg.reg?] using miss

theorem Matched.typedIntegers (m : Matched d g) : Ensures (Typing.HasOperands g) (typedInteger d fn dst names_) := by
  have closed := m.integers (fn:=fn) (dst:=dst) (inputs:=names_)
  unfold Ensures at closed ⊢
  intro op ok
  by_cases empty : d.decl.params.isEmpty <;> simp only [typedInteger,empty,↓reduceIte,pure_bind,bind_pure] at ok
  · exact closed op ok
  obtain ⟨i,index,ok⟩ := bind_ok ok
  obtain ⟨t,origin,ok⟩ := bind_ok ok
  by_cases opened : openIntegerTypes (d.slot i).ty t <;>
    simp only [opened,Bool.false_eq_true,↓reduceIte] at ok
  case neg => exact closed op ok
  obtain ⟨_,allowed,ok⟩ := bind_ok ok
  have target_ : if fn.compares then g.ty i = .boolean else (g.ty i).admitsInteger := by
    unfold openIntegerTarget at allowed
    split at allowed <;> simp_all only [↓reduceIte,m.ty]
    · exact m.expected allowed
    split at allowed <;> first | assumption | contradiction
  by_cases source_ : t.admitsInteger <;> simp only [source_,Bool.false_eq_true,↓reduceIte] at ok
  case neg => contradiction
  by_cases size_ : (names_.length == (if fn.unary then 1 else 2)) = true <;>
    simp only [size_,Bool.false_eq_true,↓reduceIte] at ok
  case neg => contradiction
  obtain ⟨operands,args,eq⟩ := bind_ok ok
  cases Except.ok.inj eq
  obtain ⟨size,items,missing⟩ := openShape m args
  have source : g.ty ((OpenArg.reads operands).head?.getD i) = t := by
    cases ids : OpenArg.reads operands with
    | cons j _ => exact (items j (by simp [ids])).2
    | nil =>
      have relation := selected origin
      split at relation
      · obtain ⟨n,mem,read⟩ := relation
        rw [missing ids n mem] at read
        contradiction
      exact (m.ty i).symm.trans relation
  have selected_ : fn.compares ∨ fn == .cast ∨ fn == .bits ∨ t = g.ty i := by
    have relation := selected origin
    split at relation
    · rename_i yes
      simp only [separate,Bool.or_eq_true] at yes
      rcases yes with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    exact .inr (.inr (.inr (relation.symm.trans (m.ty i))))
  refine ⟨?_,?_⟩
  · simp only [Typing.Shape,source]
    refine ⟨?_,target_,source_,selected_,size.trans (eq_of_beq size_),fun i h => (items i h).2⟩
    simpa only [openIntegerTypes,Bool.or_eq_true,m.ty] using opened
  simp [Typing.Traversal.openScalar,List.forall_mem_append]
  rintro role j (⟨h,_⟩ | ⟨_,rfl⟩)
  · exact (items j h).1
  · exact m.bound index

end Vive.Core.Check.OperandScope
