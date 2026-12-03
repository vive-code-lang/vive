-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Product
import ViveProofs.Renderer.Product.Selection
import ViveProofs.Renderer.Words.Progress

/-! Execution of one emitted aggregate initializer and its two field
assignments. The low field stays available when the high write changes
an input operand. -/
namespace ViveProofs.Renderer.Product
open Vive.Core Reference Native
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Product (captured pairBlock)
open ScalarC.Workers (binding)
variable {addr : Address} {store temps : Store} {hi lo : Variable} {a b : UInt64}
variable {x y prod : Expr} {s : Slots} {w : Worker} {pair : WordProducts.Pair}
variable {k : Vive.C.Scalar.Continuation}

private def vacant := (State.enter [.uwide] (fun _ => none)).locals

private def ready (a b : UInt64) := put vacant 0 ⟨.uwide,some (amount a b),false⟩

private theorem snapshot (h : Eval ((State.mk store vacant).lookup addr) prod .uwide (amount a b)) :
    (Action.initializeConst 0 prod).exec addr k (State.enter [.uwide] store) =
      k ⟨store,ready a b⟩ := by
  change (Action.initializeConst 0 prod).exec addr k ⟨store,vacant⟩ = _
  have init : vacant 0 = some ⟨.uwide,none,true⟩ := rfl
  unfold Eval at h
  simp [Action.exec,init,h,ready, -Int.natCast_mul,convert_id (fits (bound a b))]

private theorem value : Eval ((State.mk store (ready a b)).lookup addr) captured .uwide (amount a b) := rfl

/-- The initializer retains both fields across any later changes to
    the outer store. Its object stays live through both assignments. -/
theorem initialized (lhs : WordVal ((State.enter [.uwide] store).lookup addr) x a)
    (rhs : WordVal ((State.enter [.uwide] store).lookup addr) y b) :
    ∃ locals, (∀ k, (Action.initializeConst 0 (WordProduct.full x y)).exec addr k (State.enter [.uwide] store) =
        k ⟨store,locals⟩) ∧
      ∀ (s : Store), WordVal ((State.mk s locals).lookup addr) (WordProduct.high captured) (upper a b) ∧
        WordVal ((State.mk s locals).lookup addr) (WordProduct.low captured) (a*b) :=
  ⟨ready a b,fun _ => snapshot (full lhs rhs),fun _ => ⟨high value,low value⟩⟩

private theorem assign (live : Aligned w addr store s) (v : binding w i = some hi) (ty : hi.ty = .u64)
    (expr : WordVal ((State.mk store temps).lookup addr) prod a) :
    (Action.assign (.outer hi.place) prod).exec addr k ⟨store,temps⟩ =
      k ⟨writeVar store addr hi a.toNat,temps⟩ := by
  obtain ⟨_,cell⟩ := live.allocated v
  unfold WordVal Eval at expr
  simp [Action.exec,expr,State.write,State.lookup,cell,writeVar,ty,word_cast,guard]

private theorem pair_exec (live : Aligned w addr store s) (sep : Distinct w addr)
    (h : binding w pair.high = some hi) (ht : hi.ty = .u64) (l : binding w pair.low = some lo) (lt : lo.ty = .u64)
    (lhs : WordVal ((State.mk store vacant).lookup addr) x a) (rhs : WordVal ((State.mk store vacant).lookup addr) y b) :
    ∃ dest, (pairBlock x y hi lo pair.finish).exec addr store = some ⟨Vive.C.label pair.finish,dest⟩ ∧
      Aligned w addr dest (results s pair a b) := by
  have first : Aligned w addr (writeVar store addr hi (upper a b).toNat) (write s pair.high (upper a b)) :=
    live.put sep h (ht.symm ▸ word_range _) (ht.symm ▸ payload_word _)
  have last : Aligned w addr (writeVar (writeVar store addr hi (upper a b).toNat) addr lo (a*b).toNat) (results s pair a b) :=
    first.put sep l (lt.symm ▸ word_range _) (lt.symm ▸ payload_word _)
  refine ⟨_,?_,last⟩
  simp only [pairBlock,Fragment.exec_specified,execute_cons,execute_nil]
  rw [snapshot (full lhs rhs),execute_cons,assign live h ht (high value),
    execute_cons,assign first l lt (low value),execute_nil]

/-- The complete physical block implements the two word writes. -/
theorem c_step {left right : Arg} (fetch : w.fetch (Vive.C.label pc) = some block)
    (spec : ScalarC.Product.Valid w pcs pair left right block)
    (hx : readArg s left = .ok a) (hy : readArg s right = .ok b)
    (live : Aligned w w.address store s) (sep : Distinct w w.address) :
    ∃ dest, Program.step defs w ⟨Vive.C.label pc,store⟩ stack =
      .running w ⟨Vive.C.label pair.finish,dest⟩ stack ∧ Aligned w w.address dest (results s pair a b) := by
  obtain ⟨_,tx,ty,ht,lt,expected⟩ := spec
  obtain ⟨hi,h,hWord⟩ := Option.map_eq_some'.mp ht
  obtain ⟨lo,l,lWord⟩ := Option.map_eq_some'.mp lt
  obtain ⟨x,xarg,tail⟩ := Option.bind_eq_some.mp expected
  obtain ⟨y,yarg,tail⟩ := Option.bind_eq_some.mp tail
  simp [h,l] at tail
  subst block
  obtain ⟨dest,expr,stored⟩ := pair_exec live sep h hWord l lWord
    (Words.arg_value live tx xarg hx) (Words.arg_value live ty yarg hy)
  exact ⟨dest,by simp only [Program.step,fetch,expr],stored⟩

end ViveProofs.Renderer.Product
