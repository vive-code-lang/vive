-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Bitwise

namespace ViveProofs.Expressions
open Vive.Compiler.Correspondence

private def append (s : Expression.State) (body : Meaning) : Expression.State :=
  {s with actions := s.actions ++ body.actions.toArray}

private theorem appends (pure_ : body.actions.all Action.pure = true) :
    Emits s (append s body) body.actions :=
  ⟨rfl, by simp [append], pure_⟩

private theorem stages (k : Arithmetic) (wrap : Bool)
    (accepted : let body := k.stages wrap a b (s.actions.size + 1)
       (Except.ok (body.result,append s body) : Except String _) = .ok (sym,st)) :
    Computes s st sym a b (arithmetic k wrap) := by
  cases accepted
  let body := k.stages wrap a b (s.actions.size + 1)
  have emitted : Emits s (append s body) body.actions := appends (by cases wrap <;> cases k <;> rfl)
  refine ⟨body.actions,emitted,?_⟩
  intro env x y size l r p policy answer rest m ok out final eval
  have same : body = k.stages wrap a b env.size := by rw [size]
  rw [same] at eval
  have result := Arithmetic.stages_prefix l r eval
  rw [← same] at result
  by_cases pass : (wrap || k.fits x y) = true
  · rw [if_pos pass] at result
    obtain ⟨e,w,ext,held,val,next⟩ := result
    have value : arithmetic k wrap x y = some w := by
      cases wrap <;> simp_all [arithmetic] <;> simp [←val]
    rw [value]
    exact ⟨e,emitted.advances size ext,held,next⟩
  · rw [if_neg pass] at result
    have value : arithmetic k wrap x y = none := by cases wrap <;> simp_all [arithmetic]
    rw [value]
    exact result

private theorem product
    (accepted : let body := Arithmetic.frameProduct a b (s.actions.size + 1)
       (Except.ok (body.result,append s body) : Except String _) = .ok (sym,st)) :
    Computes s st sym a b (arithmetic .mul false) := by
  cases accepted
  let body := Arithmetic.frameProduct a b (s.actions.size + 1)
  have emitted : Emits s (append s body) body.actions := appends rfl
  refine ⟨body.actions,emitted,?_⟩
  intro env x y size l r p policy answer rest m ok out final eval
  have same : body = Arithmetic.frameProduct a b env.size := by rw [size]
  rw [same] at eval
  have result := Arithmetic.frameProduct_prefix l r eval
  rw [←same] at result
  by_cases pass : Arithmetic.fits .mul x y = true
  · rw [if_pos pass] at result
    obtain ⟨e,w,ext,held,val,next⟩ := result
    have value : arithmetic .mul false x y = some w := by
      simp [arithmetic,pass,Arithmetic.exactValue,←val]
    rw [value]
    exact ⟨e,emitted.advances size ext,held,next⟩
  · rw [if_neg pass] at result
    simpa [arithmetic,pass] using result

private theorem division (rem : Bool)
    (accepted : (Except.ok (.value (s.actions.size+1) (if rem then 1 else 0),
      {s with actions := s.actions.push (.divide a b)}) : Except String _) = .ok (sym,st)) :
    Computes s st sym a b (fun x y => if y = 0 then none else
      some (UInt64.ofNat (if rem then x.toNat % y.toNat else x.toNat / y.toNat))) := by
  cases accepted
  have emitted : Emits s {s with actions := s.actions.push (.divide a b)} [.divide a b] :=
    ⟨rfl, by simp, rfl⟩
  refine ⟨[.divide a b],emitted,?_⟩
  intro env x y size l r p policy answer rest m ok out final eval
  have result := Arithmetic.divide_prefix l r eval
  by_cases zero : y = 0
  · simpa [zero] using result
  · rw [if_neg zero] at result
    obtain ⟨e,q,r,ext,heldq,heldr,hq,hr,tail⟩ := result
    simp only [if_neg zero]
    refine ⟨e,emitted.advances size ext,?_,tail⟩
    cases rem
    · simpa [←hq,←size] using heldq
    · simpa [←hr,←size] using heldr

/-- Binary spellings interpreted by the unsigned word expression reader. -/
def WordOperator (token : String) : Prop :=
  token ∈ ["+","-","*","+%","-%","*%","/","%","&","|","^","<<","<<%",">>",">>%"]

/-- The expression reader emits actions exactly for the supported spellings,
    independent of the symbolic operands and the enclosing arithmetic mode. -/
theorem operator_iff : ((Expression.binary framed wrap token a b).run s).isOk ↔ WordOperator token := by
  unfold WordOperator
  constructor
  · intro accepted
    apply Decidable.byContradiction
    intro no
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    simp [Expression.binary,no] at accepted
    cases accepted
  · intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try rfl
    all_goals cases wrap <;> try rfl
    all_goals cases b <;> try rfl
    all_goals
      rename_i count
      by_cases small : count < 64 <;>
        simp only [Expression.binary,small,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> rfl

/-- Each accepted operator composes with an arbitrary continuation. A failed
    operation returns without evaluating it. A successful operation appends
    the symbolic value specified by the original token and its mode. -/
theorem operator : OperatorSound applyWord := by
  intro framed wrap token a b s sym st accepted
  have known : WordOperator token := operator_iff.mp (by rw [accepted]; rfl)
  simp only [WordOperator,List.mem_cons] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | bits
  · apply stages .add wrap
    cases framed <;> cases wrap <;> exact accepted
  · apply stages .sub wrap
    cases framed <;> cases wrap <;> exact accepted
  · cases framed
    · exact stages .mul wrap accepted
    cases wrap
    · exact product accepted
    · exact stages .mul true accepted
  · apply stages .add true
    cases framed <;> exact accepted
  · apply stages .sub true
    cases framed <;> exact accepted
  · apply stages .mul true
    cases framed <;> exact accepted
  · exact division false accepted
  · exact division true accepted
  · exact bitwise token (by simpa using bits) accepted

end ViveProofs.Expressions
