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
  · simp only [Typing.Env.intArg,IntRep.canonical,IntRep.decode_intWord _ _ range,true_and]
    exact fun on => valid.2.resolve_left (by simp [on])
  cases eq : d.index n <;> simp [integerRegister?,hit,eq,guard,Except.toOption,Option.bind]

private theorem right (m : Matched d g) (ok : rightOperand d fn ty src n = .ok b) :
    g.rightArg fn ty src b ∧ ((d.integerRegister? n).isSome → register b) := by
  unfold rightOperand at ok
  unfold Typing.Env.rightArg
  split <;> simp_all only [Bool.false_eq_true,↓reduceIte]
  · obtain ⟨count,dom,ok⟩ := bind_ok ok
    obtain ⟨typed_,hit⟩ := operand m ok
    refine ⟨?_,hit⟩
    cases b with
    | lit _ => trivial
    | reg i => exact ⟨typed_.1,by simp [typed_.2,domain dom]⟩
  exact operand m ok

private def tailArg (g : Typing.Env) (t : Ty) (src : IntDomain) (fn : IntFn) (b : Arg) :=
  (fn.unary ∧ b = .lit 0) ∨ (!fn.unary ∧ g.rightArg fn t src b)

private def hasOrigin (fn : IntFn) (dst t : Ty) (a b : Arg) :=
  if separate fn then register a ∨ register b else dst = t

private theorem pair {xs : List α} (size : xs.length = 2) : ∃ x y, xs = [x,y] := by
  cases xs <;> try contradiction
  rename_i x rest
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj size)
  exact ⟨x,y,rfl⟩

private theorem positions (m : Matched d g) {fn : IntFn} (choose : integerSource d fn dst inputs = .ok t)
    (size : inputs.length = if fn.unary then 1 else 2)
    (ok : integerArguments d fn t src inputs = .ok actual) :
    let a := actual.1
    let b := actual.2
    g.intArg t src (fn == .set) a ∧ tailArg g t src fn b ∧ hasOrigin fn dst t a b := by
  have origin := selected choose
  cases unary : fn.unary <;> simp only [unary,Bool.false_eq_true,↓reduceIte] at size
  · obtain ⟨x,y,rfl⟩ := pair size
    simp only [integerArguments,unary,Bool.false_eq_true,↓reduceIte] at ok
    obtain ⟨a,hx,ok⟩ := bind_ok ok
    obtain ⟨b,hy,done⟩ := bind_ok ok
    cases Except.ok.inj done
    obtain ⟨x_,left⟩ := operand m hx
    obtain ⟨y_,rhs⟩ := right m hy
    refine ⟨x_,.inr ⟨by simp [unary],y_⟩,?_⟩
    unfold hasOrigin
    split at origin <;> simp_all only [Bool.false_eq_true,↓reduceIte]
    obtain ⟨n,mem,slot⟩ := origin
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (left slot)
    cases List.mem_singleton.mp mem
    exact .inr (rhs slot)
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp size
  simp only [integerArguments,unary,↓reduceIte,pure_bind] at ok
  obtain ⟨a,hx,done⟩ := bind_ok ok
  cases Except.ok.inj done
  obtain ⟨x_,left⟩ := operand m hx
  refine ⟨x_,.inl ⟨unary,rfl⟩,?_⟩
  unfold hasOrigin
  split at origin <;> simp_all only [Bool.false_eq_true,↓reduceIte]
  obtain ⟨n,mem,slot⟩ := origin
  cases List.mem_singleton.mp mem
  exact .inl (left slot)

private theorem detect (origin : hasOrigin fn dst t a b) (left : g.intArg t src assign a)
    (right : tailArg g t src fn b) : Typing.intSource g dst ⟨fn,src.rep,out⟩ a b = t := by
  simp only [Typing.intSource,hasOrigin,separate] at *
  split at origin
  · rename_i yes
    have noshift : fn.shifts = false := by cases fn <;> first | rfl | contradiction
    cases a <;> cases b <;> simp_all [register,tailArg,Typing.Env.rightArg,Typing.Env.intArg]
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
  obtain ⟨_,_,_,_,_,x,y⟩ := shape
  intro k has
  refine ⟨?_,.inl rfl⟩
  rcases List.mem_append.mp has with second | first
  · rcases y with ⟨_,rfl⟩ | alt
    · contradiction
    have rhs := alt.2
    unfold Typing.Env.rightArg at rhs
    split at rhs
    · cases b <;> try contradiction
      cases List.mem_singleton.mp second
      exact rhs.1
    exact validArg rhs second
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
  cases found : fn.floatSource? t with
  | some p =>
    simp only [found] at ok
    obtain ⟨a,read,eq⟩ := bind_ok ok
    have cast : fn = .cast := by
      unfold IntFn.floatSource? at found
      split at found <;> first | contradiction | rfl
    rw [cast] at refined
    cases Except.ok.inj eq
    obtain ⟨bound,src⟩ := m.typed read
    refine ⟨⟨target m refined,src⟩,?_⟩
    rw [show Typing.operands (.scalar i (.toInt p rep a)) =
      ([(IR.Role.read,a),(.write,i)],[]) from rfl]
    simp [m.bound hit,bound]
  | none =>
    simp only [found] at ok
    obtain ⟨src,read,ok⟩ := bind_ok ok
    split at ok <;> try contradiction
    rename_i enabled
    obtain ⟨⟨_,_⟩,typed_,eq⟩ := bind_ok ok
    cases Except.ok.inj eq
    have count : inputs.length = (if fn.unary then 1 else 2) := eq_of_beq size
    have allowed : fn.checked ∨ fn == .set ∨ rep.unrestricted := by simpa [or_assoc] using enabled
    obtain ⟨a,b,origin⟩ := positions m choice count typed_
    rw [m.ty] at origin
    apply valid (m.bound hit)
    refine ⟨target m refined,allowed,?_⟩
    rw [detect origin a b]
    exact ⟨src,domain read,rfl,a,b⟩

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

private theorem openShape (m : Matched d g) (ordinary : ¬fn.shifts) (ok : openInputs d fn t names_ = .ok args) :
    args.length = names_.length ∧ (∀ i ∈ OpenArg.reads args, Typed g i t) ∧
    (OpenArg.reads args = [] → ∀ n ∈ names_, d.integerRegister? n = none) := by
  cases hit : integerEndpoint? d fn t names_ <;> simp only [openInputs,hit,pure_bind,if_neg ordinary] at ok
  · exact openArgs m ok
  cases Except.ok.inj ok
  obtain ⟨size,miss⟩ := boundShape hit
  simpa [size,OpenArg.reads,OpenArg.reg?] using miss

private theorem openShift (m : Matched d g) (shift : fn.shifts)
    (dst : i < g.slots.size) (origin : integerSource d fn (d.slot i).ty names_ = .ok t)
    (opened : openIntegerTypes (d.slot i).ty t || openCount d fn names_)
    (input : fn.admitsSource t) (size : names_.length = (if fn.unary then 1 else 2))
    (read : openInputs d fn t names_ = .ok args) :
    Typing.HasOperands g (.openScalar i (.integer fn) args) := by
  have data : t.admitsInteger := by
    have source : fn.floatSource? t = none := by cases fn <;> first | contradiction | rfl
    simpa [IntFn.admitsSource,source] using input
  have mode : fn.unary = false ∧ fn.compares = false ∧ separate fn = false := by
    cases fn <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
  have same := selected origin
  simp only [mode.2.2,Bool.false_eq_true,↓reduceIte,m.ty] at same
  subst t
  simp [mode.1] at size
  obtain ⟨x,y,rfl⟩ := pair size
  have point : integerEndpoint? d fn (g.ty i) [x,y] = none := by
    cases fn <;> first | contradiction | rfl
  simp only [openInputs,point,shift,↓reduceIte,pure_bind] at read
  split at read <;> try contradiction
  rename_i count
  obtain ⟨a,l,read⟩ := bind_ok read
  obtain ⟨b,r,eq⟩ := bind_ok read
  cases Except.ok.inj eq
  change openOperand d (g.ty i) x = .ok a at l
  change openOperand d (d.countType y) y = .ok b at r
  change (d.countType y).admitsInteger at count
  obtain ⟨_,lhs,_⟩ := openArgs m (show [x].mapM (openOperand d (g.ty i)) = .ok [a] by simp [l];rfl)
  obtain ⟨_,rhs,no⟩ := openArgs m (show [y].mapM (openOperand d (d.countType y)) = .ok [b] by simp [r];rfl)
  have both : OpenArg.reads [a,b] = OpenArg.reads [a] ++ OpenArg.reads [b] := by cases a <;> rfl
  constructor
  · simp only [Typing.Shape,shift,mode.1,mode.2.1,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,data,input,.inr (.inr (.inr trivial)),rfl,fun j h => (lhs j h).2,fun j h => ?_⟩
    · simp only [openIntegerTypes,openCount,m.ty,shift,Bool.and_eq_true,Bool.or_eq_true,or_self,true_and] at opened
      rcases opened with atDst | atCount
      · exact .inl atDst
      change (d.countType y matches .var _) = true at atCount
      cases ids : OpenArg.reads [b] with
      | nil =>
        have missing := no ids y (by simp)
        simp only [countType,missing] at atCount
        by_cases neg : y.startsWith "-" <;> simp [neg,Ty.ofIntDomain] at atCount
        split at atCount <;> contradiction
      | cons j rest =>
        have hit : j ∈ OpenArg.reads [b] := by simp [ids]
        right
        apply List.any_eq_true.mpr
        exact ⟨j,both.symm ▸ List.mem_append_right _ hit,(rhs j hit).2.symm ▸ atCount⟩
    simpa only [(rhs j h).2] using count
  simp [Typing.Traversal.openScalar,List.forall_mem_append]
  rintro role j (⟨hit,_⟩ | ⟨_,rfl⟩)
  · rcases List.mem_append.mp (both ▸ hit) with left | right
    · exact (lhs j left).1
    exact (rhs j right).1
  exact dst

theorem Matched.typedIntegers (m : Matched d g) : Ensures (Typing.HasOperands g) (typedInteger d fn dst names_) := by
  have closed := m.integers (fn:=fn) (dst:=dst) (inputs:=names_)
  unfold Ensures at closed ⊢
  intro op ok
  by_cases empty : d.decl.params.isEmpty <;> simp only [typedInteger,empty,↓reduceIte,pure_bind,bind_pure] at ok
  · exact closed op ok
  obtain ⟨i,index,ok⟩ := bind_ok ok
  obtain ⟨t,origin,ok⟩ := bind_ok ok
  by_cases opened : (openIntegerTypes (d.slot i).ty t || openCount d fn names_) = true <;>
    simp only [opened,Bool.false_eq_true,↓reduceIte] at ok
  case neg => exact closed op ok
  obtain ⟨_,allowed,ok⟩ := bind_ok ok
  have target_ : if fn.compares then g.ty i = .boolean else (g.ty i).admitsInteger := by
    unfold openIntegerTarget at allowed
    split at allowed <;> simp_all only [↓reduceIte,m.ty]
    · exact m.expected allowed
    split at allowed <;> first | assumption | contradiction
  by_cases source_ : fn.admitsSource t <;> simp only [source_,Bool.false_eq_true,↓reduceIte] at ok
  case neg => contradiction
  by_cases size_ : (names_.length == (if fn.unary then 1 else 2)) = true <;>
    simp only [size_,Bool.false_eq_true,↓reduceIte] at ok
  case neg => contradiction
  obtain ⟨operands,args,eq⟩ := bind_ok ok
  cases Except.ok.inj eq
  by_cases shift : fn.shifts
  · exact openShift m shift (m.bound index) origin opened source_ (eq_of_beq size_) args
  obtain ⟨size,items,missing⟩ := openShape m shift args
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
  · simp only [Typing.Shape,if_neg shift,source]
    refine ⟨?_,target_,source_,selected_,size.trans (eq_of_beq size_),fun i h => (items i h).2⟩
    simp only [openIntegerTypes,openCount,shift,Bool.false_and,Bool.or_false,Bool.or_eq_true,m.ty] at opened
    rcases opened with atDst | atInput
    · exact .inl atDst
    rw [←source] at atInput
    cases ids : OpenArg.reads operands <;> simp [ids] at atInput
    · exact .inl atInput
    exact .inr (List.any_eq_true.mpr ⟨_,List.mem_cons_self,atInput⟩)
  simp [Typing.Traversal.openScalar,List.forall_mem_append]
  rintro role j (⟨h,_⟩ | ⟨_,rfl⟩)
  · exact (items j h).1
  · exact m.bound index

end Vive.Core.Check.OperandScope
