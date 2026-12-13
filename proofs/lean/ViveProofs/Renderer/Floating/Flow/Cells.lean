-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Projection
import ViveProofs.Renderer.Floating.Flow.Frame

/-! A private projected word worker uses the same assignment and comparison
    syntax as an ordinary mixed worker. Its uint32_t objects hold the low
    bits of the corresponding full logical word. -/
namespace ViveProofs.Renderer.Floating.Flow.Cells
open Vive.Core Native Reference
open WordDemand (Mask narrow project stored)
open Native.FloatingC.Flow (Places homes locations)
open Native.ScalarC.Low (mask)
open Native.FloatingC.Flow.Projection (reduced Plan ExprMatches)
open Vive.C.Scalar (Variable Address Store CType Number Expr State)
open Renderer.Workers (WordVal word_cast)
open ScalarC.Workers (Formula)
variable {q : CheckedProc} {vs : Places} {w : Vive.C.Floating.Worker} {addr : Address} {s : Slots} {store : Store} {i : Nat}
variable {f : Formula}

private theorem load (h : Cells q vs addr store s) (hit : vs i = some v)
    (got : readArg (project (mask q vs) s) (.reg i) = .ok n) :
    ∃ z, Eval (lookup addr store) (.load (.outer v.place)) v.ty z ∧
      intWord z = intWord n.toNat ∧ (v.ty = .u64 ∨ narrow (mask q vs) i → z = n.toNat) := by
  obtain ⟨x,read,rfl⟩ := Low.original got
  have cell : s[i]? = some (some (.word x)) := by
    obtain ⟨v,hit,done⟩ := Result.bind_ok read
    cases v <;> try contradiction
    cases done
    exact Workers.live_cell hit
  obtain ⟨_,at_,repr⟩ := h _ _ hit
  obtain ⟨ty,bits⟩ := repr _ _ cell rfl
  rw [bits] at at_
  let n : Number := ⟨ScalarC.Low.ty (mask q vs) i, (stored (mask q vs) i x).toNat⟩
  refine ⟨_,?_,physical_bits v.ty (.word x) n,?_⟩
  · simp [Eval,Expr.eval,lookup,State.lookup,State.enter,at_,n]
  intro val
  rw [physical_value (Low.fits (mask q vs) i _) ty]
  rcases val with ok | low
  · rw [ok]; exact word_cast _
  · rw [ScalarC.Low.mask_type low hit]
    change CType.u32.convert (stored (mask q vs) i x).toNat = _
    simpa [ScalarC.Low.ty, low, WordDemand.operand] using convert_id (Low.fits (mask q vs) i x)

theorem widen (h : Cells q vs addr store s) (hit : (homes vs).arg x = some e)
    (got : readArg (project (mask q vs) s) x = .ok n) : WordVal (lookup addr store) e n := by
  cases x with
  | lit => cases Option.some.inj hit; cases got; exact eval_literal (word_range _)
  | reg i =>
    cases v : vs i <;> simp [ScalarC.Homes.arg,homes,v] at hit
    subst e
    obtain ⟨z,read,bits,eq⟩ := load h v got
    split
    · rename_i yes
      rwa [yes,eq (.inl yes)] at read
    · exact cast_bits (r:=⟨false,.u64⟩) read bits (word_range _)

theorem amount (h : Cells q vs addr store s) (hit : (reduced (mask q vs) vs).arg x = some e)
    (got : readArg (project (mask q vs) s) x = .ok n) : Words.Narrow.Amount (lookup addr store) e n := by
  cases x with
  | lit => cases Option.some.inj hit; cases got; exact ⟨.u64,eval_literal (word_range _)⟩
  | reg i =>
    cases lo : narrow (mask q vs) i
    · exact ⟨.u64,widen h (by simpa [ScalarC.Homes.arg,reduced,lo] using hit) got⟩
    cases v : vs i <;> simp [ScalarC.Homes.arg,reduced,homes,lo,v] at hit
    subst e
    obtain ⟨z,read,_,eq⟩ := load h v got
    exact ⟨_,(eq (.inr lo)) ▸ read⟩

theorem compute (h : Cells q vs addr store s) (expr : ExprMatches (mask q vs) vs dst f e)
    (got : Words.value (project (mask q vs) s) f = .ok n) :
    ∃ ty x, Eval (lookup addr store) e ty x ∧ (ScalarC.Low.ty (mask q vs) dst).convert x = (stored (mask q vs) dst n).toNat := by
  have raw : Words.Narrow.Operands (reduced (mask q vs) vs) (lookup addr store) (project (mask q vs) s) f := fun _ _ {_ _} => h.amount
  rcases expr with orig | mask_ | ⟨low,reduced⟩
  · obtain ⟨t,eval⟩ := Words.formula_eval_of (fun _ _ {_ _} => h.widen) orig got
    exact ⟨t,_,eval,Low.convert ..⟩
  · exact ⟨.u32,_,Words.Narrow.mask_eval_of raw mask_ got,Low.convert ..⟩
  obtain ⟨t,eval⟩ := Low.reduced_eval raw reduced got
  refine ⟨t,_,eval,?_⟩
  simpa [stored,low] using convert_id (Low.fits (mask q vs) dst n)

theorem write (h : Cells q vs addr store s) (apart : Separate (homes vs) addr dst)
    (hit : vs dst = some v) (ty : v.ty = ScalarC.Low.ty (mask q vs) dst)
    (expr : ExprMatches (mask q vs) vs dst f e) (got : Words.value (project (mask q vs) s) f = .ok n)
    (same : stored (mask q vs) dst n = stored (mask q vs) dst logical)
    (site : w.fetch label = some (FloatingC.Flow.assignment v e next)) :
    ∃ after, w.step host addr ⟨label,store⟩ = .running ⟨Vive.C.label next,after⟩ ∧
      Cells q vs addr after (s.set! dst (some (.word logical))) := by
  obtain ⟨z,at_,_⟩ := h _ _ hit
  obtain ⟨t,x,eval,conv⟩ := h.compute expr got
  rw [same,←ty] at conv
  refine ⟨_,?_,h.put apart hit ty logical⟩
  unfold Eval lookup at eval
  simp [Vive.C.Floating.Worker.step,site,FloatingC.Flow.assignment,Vive.C.Floating.Fragment.exec,Vive.C.Floating.redirect,
    Vive.C.Floating.Formula.eval,eval,State.write,State.lookup,at_,Renderer.Workers.writeVar,conv,guard]
  simp [State.enter,at_,conv]

theorem branch (h : Cells q vs addr store s)
    (lhs : (homes vs).arg x = some a) (rhs : (homes vs).arg y = some b)
    (left : readArg (project (mask q vs) s) x = .ok u) (right : readArg (project (mask q vs) s) y = .ok v)
    (site : w.fetch label = some (FloatingC.Flow.branch cmp a b yes no)) :
    w.step host addr ⟨label,store⟩ = .running ⟨Vive.C.label (if cmp.eval u v then yes else no),store⟩ := by
  have val := Words.cmp cmp (h.widen lhs left) (h.widen rhs right)
  unfold Test at val
  simp only [Vive.C.Floating.Worker.step,site,FloatingC.Flow.branch,Vive.C.Floating.redirect]
  rw [val]
  cases cmp.eval u v <;> rfl

end ViveProofs.Renderer.Floating.Flow.Cells
