-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Integer
import ViveProofs.Arithmetic.Floating.Truncation
import ViveProofs.Renderer.ExpressionTypes
import ViveProofs.Renderer.Words.Algebra

/-! The parsed guard tests the original IEEE encoding before writing
the truncated integer. Failure leaves both machines' stores intact. -/
namespace ViveProofs.Renderer.Floating.Flow
open Vive.Core Native Reference Reference.Machine Typed
open Vive.C.Scalar (Expr Variable Address Store CType Lookup truth Action State put execute)
open Native.FloatingC.Flow (Places homes truncated truncationWords)
open Arithmetic (AtPhysicalFrame AtFrame Representable)
open Arithmetic.Floating.Truncation (Interprets words formula_exact reference)
open Renderer.Workers (WordVal word_cast)
variable {vars : Places} {addr : Address} {store : Store} {slots : Slots}
variable {q : CheckedProc} {x y : Variable}

private theorem expr_reads (get : Lookup) : Interprets truncationWords (WordVal get) (Test get) := by
  constructor
  · intro a; exact eval_literal (word_range a)
  · intro x a y b f l r; exact Words.binary_u64 f l r
  · intro x a y b f l r; exact Words.cmp f l r
  · intro x a y b l r
    unfold Test truncationWords
    rw [Expr.eval,l,r]
    cases a <;> cases b <;> rfl
  · intro x a y b l r
    have neg : Test get (.unary .logicalNot y) (!b) := by
      rw [Test,Expr.eval,r]
      cases b <;> rfl
    unfold Test truncationWords
    rw [Expr.eval,neg,l]
    cases a <;> cases b <;> rfl
  · intro k j x a y b h l r
    have pick := Renderer.choose h l r
    cases j <;> simpa [truncationWords,WordVal,common_self,show CType.u64.promote = .u64 from rfl,word_cast] using pick

private theorem bits_loaded (live : Space vars addr store slots) (src : vars i = some x)
    (read : Arithmetic.Floating.FloatAt slots k i raw) :
    WordVal (lookup addr store) (.cast .u64 (.load (.outer x.place))) raw.toNat.toUInt64 := by
  obtain ⟨_,loaded⟩ := live.load src read (n := ⟨Vive.C.Floating.carrier k,raw.toNat⟩) rfl
  simp only [physical,isWord,Bool.false_and,Bool.false_eq_true,↓reduceIte] at loaded
  rw [← Arithmetic.Floating.word_exact k raw] at loaded
  exact eval_cast_eq loaded (word_range _)

private def tested (store : Store) (b : Bool) : State :=
  ⟨store,put (State.enter [.int] store).locals 0 ⟨.int,some (truth b).val,false⟩⟩

private theorem initialized (read : Test ((State.enter [.int] store).lookup addr) e b) :
    (Action.initializeConst 0 e).exec addr cont (State.enter [.int] store) = cont (tested store b) := by
  rw [Action.exec,read]
  cases b <;> rfl

private theorem parsed (live : Space vars addr store slots)
    (src : vars i = some x) (dst : vars j = some y) (read : Arithmetic.Floating.FloatAt slots k i raw) :
    let input := raw.toNat.toUInt64
    let result := y.ty.convert (words.value k input d).toNat
    (truncated k d x y yes no).exec addr store =
      if words.refuses k input (Vive.Core.Truncation.range k d) then some ⟨Vive.C.label no,store⟩
      else some ⟨Vive.C.label yes,put store (addr y.place) ⟨y.ty,some result,true⟩⟩ := by
  let arg := Expr.cast .u64 (.load (.outer x.place))
  let input := raw.toNat.toUInt64
  let r := Vive.Core.Truncation.range k d
  let b := words.below k input r
  let start := State.enter [.int] store
  let held := tested store b
  have before : WordVal (start.lookup addr) arg input := bits_loaded live src read
  have after : WordVal (held.lookup addr) arg input := before
  have local_ : Test (held.lookup addr) (.load (.temp 0)) b := rfl
  have init := (expr_reads _).below (p:=k) (r:=r) before
  obtain ⟨skip,output⟩ := (expr_reads _).held (p:=k) (r:=r) (d:=d) after local_
  change Test _ _ (words.refuses k input r) at skip
  change WordVal _ _ (words.value k input d) at output
  change execute _ [_,_,_] _ start = _
  rw [execute_cons,initialized init,execute_cons,branch_exec skip]
  split
  · rfl
  rw [execute_cons,execute_nil,Action.exec,output]
  obtain ⟨_,cell,_⟩ := live _ _ dst
  simp [State.write,State.lookup,held,tested,cell,guard,input,truncated]

theorem truncate_step (typed : Typing.WellTyped p root notes)
    (here : AtPhysicalFrame p root notes ⟨q,pc,slots⟩)
    (hit : q.code[pc]? = some (.step (.scalar j (.toInt k d i)) yes no))
    (live : Space vars addr store slots) (apart : Separate (homes vars) addr j)
    (src : vars i = some x) (dst : vars j = some y) (ty : y.ty = .fixed d.rep) (valid : Representable d) :
    ∃ (passed : Bool) (ss : Slots) (out : Store), let edge := if passed then yes else no
      advance p policy ⟨q,pc,slots⟩ [] mem = .ok (.next ⟨q,edge,ss⟩ [] mem) ∧
      AtPhysicalFrame p root notes ⟨q,edge,ss⟩ ∧
      (truncated k d x y yes no).exec addr store = some ⟨Vive.C.label edge,out⟩ ∧ Space vars addr out ss := by
  obtain ⟨ctx,st,types,reads,flow⟩ := AtFrame.instruction typed here hit Realizes.weaken
  have state := st.retire (.scalar j (.toInt k d i))
  have reg : ∃ raw, Arithmetic.Floating.FloatAt slots k i raw := by
    obtain ⟨_,got,shape⟩ := state.read (reads.2.1 (.read,i) List.mem_cons_self).1
    rw [types.1.2] at shape
    cases shape
    exact ⟨_,Renderer.Workers.live_cell got⟩
  obtain ⟨raw,reg⟩ := reg
  have read := (Arithmetic.Floating.read_float_iff ..).mpr reg
  let r := Vive.Core.Truncation.range k d
  have native := parsed (d:=d) (yes:=yes) (no:=no) live src dst reg
  dsimp only at native
  have decision := (reference k d raw).trans (formula_exact valid raw).symm
  cases refuses : words.refuses k raw.toNat.toUInt64 r with
  | true =>
    rw [refuses] at decision native
    simp only [↓reduceIte,Bool.false_eq_true] at decision native
    have run : runOp policy slots mem (.scalar j (.toInt k d i)) = .ok ⟨false,slots,mem⟩ := by
      simp [runOp,scalarResult,read,decision,bind,Except.bind,pure,Except.pure]
    have edge : Typing.refuses (Typing.env p q.decl notes.plan) pc ctx (.scalar j (.toInt k d i)) := by
      obtain ⟨f,vacancy⟩ := ctx
      cases vacancy <;> rfl
    refine ⟨false,slots,store,?_,flow (.refusal edge) (state.scalar types reads run),native,live⟩
    simp [advance,hit,run,bind,Except.bind,pure,Except.pure]
  | false =>
    rw [refuses] at decision native
    simp only [↓reduceIte,Bool.false_eq_true] at decision native
    obtain ⟨n,ok,bits⟩ := Option.map_eq_some.mp ((reference k d raw).symm.trans decision)
    obtain ⟨_,_,accept⟩ := Option.bind_eq_some.mp ok
    have fit := Arithmetic.range_of_contains valid (Arithmetic.checked_contains valid accept)
    rw [←bits] at decision native
    obtain ⟨num,rep,model⟩ := physical_return fit
    have kind : y.ty = (physical y.ty (integerValue d (intWord n)) num).ty := by rw [ty,model]
    have obj := live.put apart dst kind rep
    rw [ty,model] at obj
    rw [ty,convert_integer fit] at native
    have run : runOp policy slots mem (.scalar j (.toInt k d i)) =
        .ok ⟨true,slots.set! j (some (integerValue d (intWord n))),mem⟩ := by
      simp [runOp,scalarResult,read,decision,bind,Except.bind,pure,Except.pure]
    refine ⟨true,_,_,?_,flow .success (state.scalar types reads run),native,obj⟩
    simp [advance,hit,run,bind,Except.bind,pure,Except.pure]

end ViveProofs.Renderer.Floating.Flow
