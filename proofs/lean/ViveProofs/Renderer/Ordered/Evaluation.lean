-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Formula
import ViveProofs.Renderer.Ordered.Guard
import ViveProofs.Renderer.Words.Snapshots

/-! The short-circuit fallback occurs before the count write. On
admission the destination receives exactly the mathematical count. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Renderer.Workers (WordVal word_cast)
variable {get : Lookup} {x y d : Expr} {a b step : UInt64} {inclusive : Bool}

theorem WordInput.literal (a : UInt64) : WordInput get (Forward.word a) a := by
  refine ⟨rfl,?_⟩
  have bound := a.toNat_lt
  unfold Forward.word WordVal Eval
  rw [Expr.eval,if_pos]
  change 0 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 2^64-1
  omega

theorem WordInput.minus (hx : WordInput get x a) (hy : WordInput get y b) :
    WordInput get (.binary .sub x y) (a-b) :=
  ⟨word_sub_type hx.1 hy.1,(eval_binary .sub hx.2 hy.2).trans (Words.sub a b)⟩

theorem WordInput.dec (hx : WordInput get x a) :
    WordInput get (.binary .sub x (.literal .int 1)) (a-1) := by
  constructor
  · rw [Expr.type,hx.1]; rfl
  · unfold WordVal Eval
    rw [Expr.eval,hx.2]
    exact Words.sub a 1

theorem WordInput.inc (hx : WordInput get x a) :
    WordInput get (.binary .add x (.literal .int 1)) (a+1) := by
  constructor
  · rw [Expr.type,hx.1]; rfl
  · unfold WordVal Eval
    rw [Expr.eval,hx.2]
    exact Words.add a 1

theorem WordInput.div (hx : WordInput get x a) (hy : WordInput get y b) (nz : b ≠ 0) :
    WordInput get (.binary .div x y) (a/b) := by
  constructor
  · rw [Expr.type,hx.1,hy.1]; rfl
  · exact (eval_binary .div hx.2 hy.2).trans (Words.Division.quotient nz)

namespace Forward
open Vive.C.Scalar.Ordered.Forward

theorem active_eval (hx : WordInput get x a) (hy : WordInput get y b) :
    (active inclusive x y).eval get = some (truth ((cmp inclusive).eval a b)) := by
  cases inclusive
  · exact Words.cmp .lt hx.2 hy.2
  · exact Words.cmp .le hx.2 hy.2

theorem quotient_eval (hx : WordInput get x a) (hy : WordInput get y b) (hd : WordInput get d step)
    (nz : step ≠ 0) : WordInput get (quotient inclusive x y d) (index inclusive a b step) := by
  cases inclusive
  · exact (hy.minus hx).dec.div hd nz
  · exact (hy.minus hx).div hd nz

theorem capacity_eval (hx : WordInput get x a) (hd : WordInput get d step) (nz : step ≠ 0) :
    WordInput get (capacityExpr x d) (capacity a step) :=
  ((WordInput.literal maximum).minus hx).div hd nz

theorem term_eval (hx : WordInput get x a) (hy : WordInput get y b) (hd : WordInput get d step)
    (nz : step ≠ 0) :
    WordVal get (term inclusive x y d) (if (cmp inclusive).eval a b then index inclusive a b step+1 else 0) := by
  have plus := (quotient_eval (inclusive := inclusive) hx hy hd nz).inc
  exact or_zero (active_eval hx hy) plus.1 (fun _ => plus.2)

private theorem ge (a b : UInt64) :
    binary .ge (Words.number a) (Words.number b) = some (truth (decide (¬a<b))) := by
  change some (truth (CType.u64.convert a.toNat ≥ CType.u64.convert b.toNat)) = _
  simp [word_cast,UInt64.lt_iff_toNat_lt]

theorem reject_eval (hx : WordInput get x a) (hy : WordInput get y b) (hd : WordInput get d step)
    (nz : step ≠ 0) :
    (reject inclusive x y d).eval get = some (truth ((count? inclusive a b step).isNone)) := by
  have cmp := (eval_binary .ge (quotient_eval (inclusive := inclusive) hx hy hd nz).2
    (capacity_eval hx hd nz).2).trans (ge _ _)
  rw [reject,Expr.eval,active_eval hx hy,cmp]
  unfold count?
  cases (Forward.cmp inclusive).eval a b
  · rfl
  · by_cases go : index inclusive a b step < capacity a step <;> simp [go,truth]

theorem assignment (hx : WordInput get x a) (hy : WordInput get y b) (hd : WordInput get d step)
    (nz : step ≠ 0) (hit : count? inclusive a b step = some n) :
    WordVal get (term inclusive x y d) n := by
  have f := term_eval (inclusive := inclusive) hx hy hd nz
  unfold count? at hit
  split at hit <;> simp_all <;> exact f

theorem execute_actions {s : State} (hx : WordInput (s.lookup addr) x a) (hy : WordInput (s.lookup addr) y b)
    (nz : step ≠ 0) :
    execute addr (actions inclusive x y step dst fallback) k s =
      match count? inclusive a b step with
      | none => some ⟨fallback,s.store⟩
      | some n => (s.write addr dst n.toNat).bind k := by
  have h := reject_eval (inclusive := inclusive) hx hy (WordInput.literal step) nz
  cases hit : count? inclusive a b step with
  | none =>
    rw [hit] at h
    simp only [execute,executeWith,actions,List.foldr_cons,List.foldr_nil,Action.exec,h]
    rfl
  | some n =>
    rw [hit] at h
    have f := assignment hx hy (WordInput.literal step) nz hit
    unfold WordVal Eval at f
    simp only [execute,executeWith,actions,List.foldr_cons,List.foldr_nil,Action.exec,h,f]
    rfl

end Forward

theorem forward_params {p : CountParams} (ok : p.forward? = some inclusive) :
    p = .forward inclusive p.step ∧ p.step ≠ 0 := by
  simp only [CountParams.forward?] at ok
  split at ok
  · rename_i good
    cases Option.some.inj ok
    exact good
  · contradiction

theorem execute_count {s : State} {c : Count} {f : Forward.Spec} (spec : c.forward? = some f)
    (body : c.actions? dst fallback = some as)
    (hx : WordInput (s.lookup addr) f.start a) (hy : WordInput (s.lookup addr) f.limit b) :
    execute addr as k s =
      match (ascent f.cmp f.step).count? a.toNat b.toNat with
      | none => some ⟨fallback,s.store⟩
      | some n => (s.write addr dst n).bind k := by
  cases c with
  | «inline» hi lo =>
    cases Option.some.inj spec
    cases Option.some.inj body
    obtain ⟨n,hit,value⟩ := increasing (t := ascent .lt 1) hy hx rfl rfl rfl rfl
    change (distance hi lo).eval _ = _ at value
    change execute _ _ _ _ = match (ascent .lt 1).count? a.toNat b.toNat with
      | none => some ⟨fallback,s.store⟩
      | some n => (s.write addr dst n).bind k
    rw [hit]
    simp only [execute,executeWith,List.foldr_cons,List.foldr_nil,Action.exec,value]
    rfl
  | runtime start limit p =>
    obtain ⟨i,mode,form⟩ := Option.bind_eq_some.mp spec
    have nz := (forward_params mode).2
    cases Option.some.inj form
    simp only [Count.actions?,mode,Option.bind_eq_bind,Option.bind,Option.pure_def,Option.some.injEq] at body
    subst as
    simp only [Forward.Spec.cmp,Forward.count_exact i nz]
    rw [Forward.execute_actions hx hy nz]
    cases Forward.count? i a b p.step <;> rfl

end ViveProofs.Renderer.Ordered
