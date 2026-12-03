-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Demand.Frame
import ViveProofs.Renderer.Product.Emission

/-! Both original operands for a fused product are determined
    by the physical store and the reachable high product. -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open Reference Native Reference.Machine
open Vive.Analysis (Visit)
open Vive.C.Scalar
open Width (rep)
open Renderer.Statement (plain)
open Product (write upper results)
open Product.Emission (Issued Locations)
open WordDemand (operand)

variable {mask : WordDemand.Mask} {q : CheckedProc} {pc dst yes no : Nat} {pair : WordProducts.Pair} {x y : Arg} {a b : UInt64}
variable {slots : Slots} {f : Bin} {loc : Locations} {store : Store} {addr : Address} {e : Emitter}

/-- The high multiply demands the original operands. When it comes
    second, its two inputs remain live across the first destination
    write, including the swapped-operand form. -/
theorem Law.product_inputs (law : Law q bound mask) (visit : Visit (RawStep q policy) start pc slots)
    (site : q.code[pc]? = some (.step (.bin f dst x y) yes no))
    (found : WordProducts.followedBy? q f dst x y yes = some pair)
    (left : readArg slots x = .ok a) (right : readArg slots y = .ok b) (m : Memory) :
    operand mask x a = a ∧ operand mask y b = b := by
  obtain ⟨second,other,l,r,fail,next,order,_,inputL,inputR,same⟩ := Product.selected found
  cases order with
  | high => exact law.high site visit left right
  | low =>
    let mid := write slots pair.low (a*b)
    have run : runOp policy slots m (.bin .mul pair.low x y) = .ok ⟨true,mid,m⟩ := by
      simp [runOp,left,right,bind,Except.bind,pure,Except.pure,mid,Product.write,IR.Bin.eval]
    have reached : Visit (RawStep q policy) start yes mid := visit.next (.op site run)
    have le := Product.unchanged (s := slots) (v := a*b) inputL
    have re := Product.unchanged (s := slots) (v := a*b) inputR
    rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact law.high next reached (le.trans left) (re.trans right)
    · obtain ⟨rhs,lhs⟩ := law.high next reached (le.trans right) (re.trans left)
      exact ⟨lhs,rhs⟩

theorem product (cert : Issued e pair x y stmt loc) (chosen_ : Chosen e.toProcedure)
    (visit : Visit (RawStep e.proc policy) start pc slots)
    (site : e.proc.code[pc]? = some (.step (.bin f dst x y) yes no))
    (types : Typing.HasOperands (Typing.env graph e.proc.decl plan) (.bin f dst x y))
    (found : WordProducts.followedBy? e.proc f dst x y yes = some pair)
    (left : readArg slots x = .ok a) (right : readArg slots y = .ok b)
    (live : Frame e addr store slots)
    (h : Writable store addr loc.high (rep (e.lowWords.contains pair.high)))
    (l : Writable store addr loc.low (rep (e.lowWords.contains pair.low))) :
    let next := results slots pair a b
    let out := loc.result store addr (e.lowWords.contains pair.high) (e.lowWords.contains pair.low) a b
    (∃ mid, advance graph policy ⟨e.proc,pc,slots⟩ stack m = .ok (.next ⟨e.proc,yes,mid⟩ stack m) ∧
      advance graph policy ⟨e.proc,yes,mid⟩ stack m = .ok (.next ⟨e.proc,pair.finish,next⟩ stack m)) ∧
    (∀ uses, execText (plain uses stmt) addr store = some ⟨Vive.C.label pair.finish,out⟩) ∧
    (Separate e addr slots pair.high loc.high →
      Separate e addr (write slots pair.high (upper a b)) pair.low loc.low → Frame e addr out next) := by
  obtain ⟨mask,link⟩ := chosen_
  obtain ⟨ls,rs⟩ := input_types types
  obtain ⟨unchangedL,unchangedR⟩ := link.1.product_inputs visit site found left right m
  have lhs := live.carrier link ls cert.left left [.uwide]
  have rhs := live.carrier link rs cert.right right [.uwide]
  rw [unchangedL] at lhs
  rw [unchangedR] at rhs
  refine ⟨Product.advances site found left right,fun uses => cert.effect lhs rhs h l,?_⟩
  intro first second
  exact (live.write cert.high first _).write cert.low second _

end ViveProofs.Renderer.Words.Demand
