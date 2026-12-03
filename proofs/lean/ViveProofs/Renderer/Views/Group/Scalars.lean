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

theorem helper {im : Image p root sym unit} (mem : f ∈ im.all)
    (use_ : WordHelpers.Uses f.definition.text name kind C.Views.Packed.tokens) :
    ∃ text ∈ unit.declarations, C.Scalar.WordHelper.Matches name kind text := by
  obtain ⟨ts,got,uses⟩ := use_
  obtain ⟨source,src,eq⟩ := C.Scalar.Parser.helper_referencesIn f.definition.parsed
  cases Option.some.inj (got.symm.trans src)
  apply (im.helpers f mem).find
  rw [eq,WordHelpers.references_iff]
  exact uses

private theorem operand (ok : (homes vars).arg a = some e) : ViewC.reads vars a e := by
  cases a with
  | lit n => cases ok; exact ⟨rfl,rfl⟩
  | reg i =>
    obtain ⟨p,pos,eq⟩ := Option.bind_eq_some.mp ok
    have valid := (Option.filter_eq_some.mp pos).2
    cases eq
    exact eq_of_beq valid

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

theorem scalarAtom (h : ViewC.Group.Scalar q pc vars (.step op y n) b) : atom op := by
  cases h with
  | known => rfl
  | assigned w _ _ =>
    rw [←w.same]
    cases w.formula <;> rfl

private theorem inputs (form : Formula) :
    (Core.Typing.operands (form.source dst)).2 = form.args.reverse.flatMap Typed.registers := by
  cases form with
  | word x | zeros _ x => cases x <;> rfl
  | binary _ x y => cases x <;> cases y <;> rfl
  | select _ x y a b => cases x <;> cases y <;> cases a <;> cases b <;> rfl

private theorem readable (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q init pc s)
    (form : Formula) (site : q.code[pc]? = some (.step (form.source dst) y n)) : Words.Readable s form := by
  obtain ⟨types,req⟩ := Typed.local_operands typed here.position.reached site
  have args := Typed.wordArgs types req (by cases form <;> rfl)
  rw [Typed.WordArgs,inputs] at args
  have held := (here.physical.retire (form.source dst)).forget.facts (args := #[])
  intro x mem
  apply held.word
  apply Typed.word_registers.mp
  exact fun j hj => args j (List.mem_flatMap.mpr ⟨x,List.mem_reverse.mpr mem,hj⟩)

theorem scalar (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q start pc s)
    (site : q.code[pc]? = some (.step op yes no)) (state : Storage vars.length m s c) (rule : ViewC.Group.Scalar q pc vars (.step op yes no) b)
    (history : Reference.History p policy q start pc s) (ran : runOp policy s m op = .ok effect) :
    Follows b vars m c yes no effect := by
  have seen := history.toRaw
  cases rule with
  | known plan valid =>
    obtain ⟨x,left,rest⟩ := Result.bind_ok ran
    obtain ⟨y,right,e⟩ := Result.bind_ok rest
    cases e
    have found := decided valid seen left right
    exact ⟨c,by simp [Block.eval,found],state,.refl⟩
  | assigned w expr bind_ =>
    obtain ⟨dst,form,rfl⟩ := w
    obtain ⟨n,got⟩ := Words.formula_reads_of (readable typed here form site)
    have values : Words.OperandValues (homes vars) (C.Views.lookup vars c) s form :=
      fun _ _ _ _ read val => state.arg val (operand read)
    obtain ⟨_,term⟩ := Words.Narrow.rendered_of (fun plan => plan.upper_on_visit seen)
      values (fun a mem _ _ h value_ => ⟨.u64,values a mem h value_⟩) expr got
    rw [Words.formula_run got] at ran
    cases ran
    exact assigned state bind_ (converted term)

end ViveProofs.Renderer.Views.Group
