-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Facts
import ViveProofs.Renderer.Words.Step
import ViveProofs.Renderer.WordHelpers

/-! A typed activation supplies every operand of the C formula,
    including both branches of an eager value selection. Word
    assignments preserve the complete shared byte heap. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Vars Block)
open ScalarC.Workers (Formula)
variable {vars : Vars} {pc : Nat} {s : Slots} {c : C.Views.Slots} {m : Memory}

theorem helper {cfg : Fields p root} {im : Image p root sym unit cfg extraRule} (mem : f ∈ im.all)
    (use_ : WordHelpers.Uses f.definition.text name kind C.Views.Packed.tokens) :
    ∃ text ∈ unit.declarations, C.Scalar.WordHelper.Matches name kind text := by
  obtain ⟨ts,got,uses⟩ := use_
  obtain ⟨source,src,eq⟩ := C.Views.Parser.references f.definition.parsed
  cases Option.some.inj (got.symm.trans src)
  apply (im.helpers f mem).find
  rw [eq,WordHelpers.references_iff]
  exact uses

private theorem operand (ok : (homes vars).arg a = some e) : ViewC.reads vars a e := by
  cases a with
  | lit n => cases ok; exact ⟨rfl,rfl⟩
  | reg i =>
    obtain ⟨p,pos,eq⟩ := Option.bind_eq_some.mp ok
    have valid : C.Views.number? vars p = some i := eq_of_beq (Option.filter_eq_some.mp pos).2
    cases eq
    by_cases low : C.Views.word32 vars i <;> simp [homes,low,ViewC.reads,C.Views.word?,valid]

private theorem rawOperand (h : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c) (ok : (raw vars).arg a = some e)
    (read : readArg s a = .ok x) : ByteAccess.Parsing.Word (C.Views.lookup vars c) e x := by
  cases a with
  | lit n =>
    cases ok
    exact asWord (h.arg read ⟨rfl,rfl⟩)
  | reg i =>
    obtain ⟨p,pos,eq⟩ := Option.bind_eq_some.mp ok
    have valid : C.Views.number? vars p = some i := eq_of_beq (Option.filter_eq_some.mp pos).2
    cases eq
    refine ⟨_,numberCell valid (h.number valid read),?_⟩
    split
    · have := norm.read (h.number valid read) (by assumption)
      change (x.toNat : Int) ≤ 2^32 - 1
      omega
    · exact (word_range x).2

private theorem present (h : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c) (ok : presented vars a e)
    (read : readArg s a = .ok x) : ByteAccess.Parsing.Word (C.Views.lookup vars c) e x :=
  ok.elim (fun hit => asWord (h.arg read (operand hit))) (fun hit => rawOperand h norm hit read)

private theorem test (h : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c) (ok : tested vars cmp a b e)
    (lhs : readArg s a = .ok x) (rhs : readArg s b = .ok y) : C.Views.test (C.Views.lookup vars c) e = some (cmp.eval x y) := by
  unfold tested at ok
  split at ok <;> try contradiction
  obtain ⟨rfl,l,r⟩ := ok
  have left := present h norm l lhs
  have right := present h norm r rhs
  cases cmp with
  | eq => exact condition (left.equal right)
  | lt => exact condition (left.lt right)
  | le => exact condition (left.le right)

private theorem stored {i : Nat} (bound : i < s.size) (n : UInt64) :
    readArg (s.set! i (some (.word n))) (.reg i) = .ok n := by
  simp [readArg,liveAt,Array.set!_eq_setIfInBounds,bound,bind,pure,Except.bind,Except.pure]

private theorem fitting {plan : ScalarC.Workers.Bounds q} (correct : Accurate rows p policy q start) (permits : storableWith rows plan vars pc i)
    (trace : StagedPath p policy q start pc s) (hit : readArg s (.reg i) = .ok n) : C.Views.Fits vars i n := by
  intro low
  rcases Bool.or_eq_true_iff.mp permits with permits | bound
  case inr => exact correct.bound trace bound hit
  simp only [storable,low,Bool.not_true,Bool.false_or] at permits
  cases cap : plan.get.upper? pc (.reg i) with
  | none => simp [cap] at permits
  | some k =>
    exact Nat.lt_of_le_of_lt (plan.get.upper_on_visit trace.toRaw cap hit) (by simpa [cap] using permits)

private theorem converted {get : C.Scalar.Lookup} {x : UInt64} (term : Eval get e t x.toNat) :
    C.Views.value get e = some x := by
  rw [C.Views.value,term]
  simp [C.Views.toWord,Workers.word_cast]

private theorem decided {bounds : ScalarC.Workers.Bounds q} (valid : edge bounds pc cmp a b y n = some d)
    (history : Analysis.Visit (RawStep q policy) start pc s)
    (lhs : readArg s a = .ok x) (rhs : readArg s b = .ok v) : (if cmp.eval x v then y else n) = d := by
  cases get : ScalarC.Workers.decided bounds pc cmp a b y n with
  | some dest =>
    simp [edge,get] at valid
    rw [←valid]
    exact Words.decided_edge bounds history get lhs rhs
  | none =>
    simp only [edge,get] at valid
    obtain ⟨flag,found,eq⟩ := Option.map_eq_some'.mp valid
    rwa [StoredWord.Threshold.decides found history lhs rhs]

private theorem decidedWith {bounds : ScalarC.Workers.Bounds q} (correct : Accurate rows p policy q start)
    (history : StagedPath p policy q start pc s) (valid : edgeWith rows bounds pc cmp a b y n = some d)
    (lhs : readArg s a = .ok x) (rhs : readArg s b = .ok v) : (if cmp.eval x v then y else n) = d := by
  cases get : edge bounds pc cmp a b y n with
  | some dest => simp [edgeWith,get] at valid; exact valid ▸ decided get history.toRaw lhs rhs
  | none =>
    simp only [edgeWith,get] at valid
    obtain ⟨flag,found,eq⟩ := Option.map_eq_some'.mp valid
    rwa [correct.selected history found lhs rhs]

theorem scalarAtom (h : ScalarWith rows q pc vars (.step op y n) b) : atom op := by
  cases h with
  | known | compared | copied | moved => rfl
  | assigned w _ _ _ _ =>
    rw [←w.same]
    cases w.formula <;> rfl

private theorem inputs (form : Formula) :
    (Core.Typing.operands (form.source dst)).2 = form.args.reverse.flatMap Typed.registers := by
  cases form with
  | word x | zeros _ x => cases x <;> rfl
  | binary _ x y => cases x <;> cases y <;> rfl
  | select _ x y a b => cases x <;> cases y <;> cases a <;> cases b <;> rfl

theorem formulaReadable (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q init pc s)
    (form : Formula) (site : q.code[pc]? = some (.step (form.source dst) y n)) : Words.Readable s form := by
  obtain ⟨types,req⟩ := Typed.local_operands typed here.position.reached site
  have args := Typed.wordArgs types req (by cases form <;> rfl)
  rw [Typed.WordArgs,inputs] at args
  have held := (here.physical.retire (form.source dst)).forget.facts (args := #[])
  intro x mem
  apply held.word
  apply Typed.word_registers.mp
  exact fun j hj => args j (List.mem_flatMap.mpr ⟨x,List.mem_reverse.mpr mem,hj⟩)

theorem scalarWith (correct : Accurate rows p policy q start) (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q start pc s)
    (site : q.code[pc]? = some (.step op yes no)) (state : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c)
    (rule : ScalarWith rows q pc vars (.step op yes no) b)
    (history : StagedPath p policy q start pc s) (ran : runOp policy s m op = .ok effect) :
    Follows b vars m c yes no effect locs := by
  have seen := history.toRaw
  cases rule with
  | known plan valid =>
    obtain ⟨x,left,rest⟩ := Result.bind_ok ran
    obtain ⟨y,right,e⟩ := Result.bind_ok rest
    cases e
    have found := decidedWith correct history valid left right
    exact ⟨c,by simp [Block.eval,found],state,.refl⟩
  | @compared cmp x y e yes no rule =>
    obtain ⟨a,left,rest⟩ := Result.bind_ok ran
    obtain ⟨b,right,eq⟩ := Result.bind_ok rest
    cases eq
    refine ⟨_,?_,state,.refl⟩
    simp [Block.eval,test state norm rule left right]
    cases cmp.eval a b <;> rfl
  | copied plan perm bind_ value_ =>
    obtain ⟨x,read,eq⟩ := Result.bind_ok ran
    cases eq
    have fit := fitting correct perm (history.op site ran) (stored (state.inside (number_bound bind_)) x)
    obtain ⟨_,term,_⟩ := present state norm value_ read
    exact assignedWithin state bind_ fit (converted term)
  | @moved yes dst target src val no plan perm bind_ value_ ty =>
    obtain ⟨x,read⟩ := readWordUse typed here site (role := .take) (by operand_facts at ⊢) rfl ty
    obtain ⟨v,live,eq⟩ := Result.bind_ok read
    cases v <;> cases eq
    have trace := history.op site ran
    simp [runOp,live,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    have cleared := state.clear src
    have fit := fitting correct perm trace (stored (cleared.inside (number_bound bind_)) x)
    obtain ⟨_,term,_⟩ := present state norm value_ read
    exact assignedWithin cleared bind_ fit (converted term)
  | assigned w plan permits expr bind_ =>
    obtain ⟨dst,form,rfl⟩ := w
    obtain ⟨n,got⟩ := Words.formula_reads_of (formulaReadable typed here form site)
    have values : Words.OperandValues (homes vars) (C.Views.lookup vars c) s form :=
      fun _ _ _ _ read val => state.arg val (operand read)
    have physical : Words.Narrow.Operands (raw vars) (C.Views.lookup vars c) s form := by
      intro _ _ _ _ h val
      obtain ⟨_,term,_⟩ := rawOperand state norm h val
      exact ⟨_,term⟩
    obtain ⟨_,term⟩ := expr.elim
      (fun h => Words.Narrow.rendered_of (fun plan => plan.upper_on_visit seen) values physical h got)
      (fun h => Words.Narrow.rendered_of (fun plan => plan.upper_on_visit seen) values
        (fun a mem _ _ place val => ⟨.u64,values a mem place val⟩) h got)
    have written := Words.formula_run (policy := policy) (m := m) (dst := dst) got
    have fit := fitting correct permits (history.op site written) (stored (state.inside (number_bound bind_)) n)
    rw [written] at ran
    cases ran
    exact assignedWithin state bind_ fit (converted term)

theorem scalar (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q start pc s)
    (site : q.code[pc]? = some (.step op yes no)) (state : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c)
    (rule : ViewC.Group.Scalar q pc vars (.step op yes no) b)
    (history : Reference.History p policy q start pc s) (ran : runOp policy s m op = .ok effect) :
    Follows b vars m c yes no effect locs :=
  scalarWith (rows := blank) (by intro _ _ _ _ bad; contradiction) typed here site state norm rule (.lift history) ran

end ViveProofs.Renderer.Views.Group
