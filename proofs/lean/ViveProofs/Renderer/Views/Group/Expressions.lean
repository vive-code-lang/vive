-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Scalars
import ViveProofs.Renderer.Views.Group.Facts
import ViveProofs.Renderer.Words.Step
import ViveProofs.Renderer.Low.Reduced

/-! Operand lookup at wide and narrow physical homes. A generated
    right-hand side has the specified result after conversion to
    the destination type, including modular uint32_t arithmetic. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Vars Block)
open ScalarC.Workers (Formula)
variable {vars : Vars} {pc : Nat} {s : Slots} {c : C.Views.Slots} {m : Memory}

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

theorem operandSource (ok : (homes vars).arg a = some e) : ViewC.reads vars a e := by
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

theorem present (h : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c) (ok : presented vars a e)
    (read : readArg s a = .ok x) : ByteAccess.Parsing.Word (C.Views.lookup vars c) e x :=
  ok.elim (fun hit => asWord (h.arg read (operandSource hit))) (fun hit => rawOperand h norm hit read)

theorem compare_values (h : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c) (ok : tested vars cmp a b e)
    (lhs : readArg s a = .ok x) (rhs : readArg s b = .ok y) : C.Views.test (C.Views.lookup vars c) e = some (cmp.eval x y) := by
  unfold tested at ok
  split at ok
  · obtain ⟨rfl,l,r⟩ := ok
    have left := present h norm l lhs
    have right := present h norm r rhs
    cases cmp with
    | eq => exact condition (left.equal right)
    | lt => exact condition (left.lt right)
    | le => exact condition (left.le right)
  · obtain ⟨rfl,same⟩ := ok
    obtain ⟨_,l,rest⟩ := Option.bind_eq_some.mp same
    obtain ⟨_,r,eq⟩ := Option.map_eq_some'.mp rest
    rw [← eq]
    exact condition (Words.short_test (h.arg lhs (operandSource l)) (h.arg rhs (operandSource r)))
  · contradiction

theorem converted {get : C.Scalar.Lookup} {x : UInt64} (term : Eval get e t x.toNat) :
    C.Views.value get e = some x := by
  rw [C.Views.value,term]
  simp [C.Views.toWord,Workers.word_cast]

theorem computedWithin (state : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c)
    (upper : ∀ plan : StoredWord.Plan q, Words.Narrow.Bounded plan pc s)
    (expr : Output q pc vars i form e) (got : Words.value s form = .ok n) :
    ∃ v, C.Views.value (C.Views.lookup vars c) e = some v ∧
      C.Views.convert (C.Views.word32 vars i) v = C.Views.convert (C.Views.word32 vars i) n ∧
      (C.Views.Fits vars i n → v = n) := by
  have values : Words.OperandValues (homes vars) (C.Views.lookup vars c) s form :=
    fun _ _ _ _ read val => state.arg val (operandSource read)
  have physical : Words.Narrow.Operands (raw vars) (C.Views.lookup vars c) s form := by
    intro _ _ _ _ h val
    obtain ⟨_,term,_⟩ := rawOperand state norm h val
    exact ⟨_,term⟩
  rcases expr with (full | wide) | ⟨low,reduced⟩
  · obtain ⟨_,term⟩ := Words.Narrow.rendered_of upper values physical full got
    exact ⟨_,converted term,rfl,fun _ => rfl⟩
  · obtain ⟨_,term⟩ := Words.Narrow.rendered_of upper values
      (fun a mem _ _ place val => ⟨.u64,values a mem place val⟩) wide got
    exact ⟨_,converted term,rfl,fun _ => rfl⟩
  · obtain ⟨t,term⟩ := Low.reduced_eval physical reduced got
    have seen : Eval (C.Views.lookup vars c) e t n.toUInt32.toUInt64.toNat := by simpa using term
    refine ⟨_,converted seen,by simp only [low,C.Views.convert,if_true,UInt32.toUInt32_toUInt64],?_⟩
    intro fits
    simpa [C.Views.convert,low] using fits.exact

theorem computed (state : Storage vars.length m s c locs) [Named locs vars] (norm : C.Views.Normalized vars c)
    (upper : ∀ plan : StoredWord.Plan q, Words.Narrow.Bounded plan pc s)
    (expr : Output q pc vars i form e) (got : Words.value s form = .ok n) :
    ∃ v, C.Views.value (C.Views.lookup vars c) e = some v ∧
      C.Views.convert (C.Views.word32 vars i) v = C.Views.convert (C.Views.word32 vars i) n := by
  obtain ⟨v,read,eq,_⟩ := computedWithin state norm upper expr got
  exact ⟨v,read,eq⟩

theorem assignedAs (state : Storage vars.length m s c locs) (dst : C.Views.number? vars target = some i)
    (read : C.Views.value (C.Views.lookup vars c) e = some value_) :
    Follows (.assign target e (C.label yes)) vars m c yes no
      ⟨true,s.set! i (some (.word (C.Views.convert (C.Views.word32 vars i) value_))),m⟩ locs := by
  have ok : i < c.size := state.physical_bound (number_bound dst)
  refine ⟨_,?_,state.updated (number_bound dst) .word,.assign _ _⟩
  simp [Block.eval,read,C.Views.putWord,dst,ok,guard]

end ViveProofs.Renderer.Views.Group
