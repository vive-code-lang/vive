-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWordBounds
import Vive.Core.WordNarrow
import ViveProofs.Renderer.Words.Selection
import ViveProofs.Renderer.Words.Blend
import ViveProofs.Renderer.Words.LowBits

/-! A narrower C computation is exact when the operand bounds at this
    reached instruction exclude discarded bits and excessive shifts. -/
namespace ViveProofs.Renderer.Words.Narrow
open Vive.Core Native Reference Vive.C.Scalar
open Renderer.Workers ScalarC.Workers
open WordNarrow (Fits)
variable {get : Lookup} {x y yes no : Expr} {a b c d : UInt64}

private theorem fit32 (h : Fits a) : CType.u32.Fits a.toNat :=
  unsigned_fits .u32 rfl h

private theorem convert32 (h : Fits a) : CType.u32.convert a.toNat = a.toNat := convert_id (fit32 h)

abbrev Amount (get : Lookup) (e : Expr) (n : UInt64) := ∃ ty, Eval get e ty n.toNat

def Operands (homes : ScalarC.Homes) (get : Lookup) (slots : Slots) (f : Formula) :=
  ∀ x ∈ f.args, ∀ {e v}, homes.arg x = some e → readArg slots x = .ok v → Amount get e v

private theorem cast32 (read : Amount get x a) (fit : Fits a) :
    Eval get (small x) .u32 a.toNat := by
  obtain ⟨_, read⟩ := read
  simp only [small, Eval, Expr.eval, read]
  simp [converted,convert32 fit]

private theorem from32 (read : Amount get x a) (fit : Fits a) :
    WordVal get (.wordCount .from32 x) (Vive.BitEnd.high.count a) := by
  obtain ⟨_, read⟩ := read
  have pattern : CType.u32.pattern a.toNat = a.toNat := by
    change (CType.u32.convert a.toNat).toNat = _
    rw [convert32 fit]; rfl
  unfold WordVal Eval
  rw [Expr.eval,read]
  simp [Helpers.specified,Counter.apply,Counter.parameter,Counter.side,pattern,Vive.BitCount.correct]

private theorem shr32 (read : Amount get x a) (fit : Fits a)
    (count : b.toNat % 64 < 32) (shiftBy : Eval get y t (b.toNat % 64 : Nat)) :
    Eval get (.binary .shr (small x) y) .u32 ((IR.Bin.shr.eval a b).toNat) := by
  let k := b.toNat % 64
  unfold Eval
  rw [eval_binary _ (cast32 read fit) shiftBy]
  change (if (0 : Int) ≤ k ∧ (k : Int) < 32 then
    some (Number.mk .u32 ((a.toNat : Int) >>> k)) else none) = _
  rw [if_pos (by omega)]
  simp [IR.Bin.eval,k,UInt64.toNat_shiftRight,UInt64.toNat_mod,Int.natCast_shiftRight]

theorem bounded_shift (left : Amount get x a) (right : Amount get y b)
    (fit : Fits a) (dist : b.toNat < 32) :
    Eval get (.binary .shr (small x) (small y)) .u32 ((IR.Bin.shr.eval a b).toNat) := by
  apply shr32 (t := .u32) left fit (by omega)
  rw [Nat.mod_eq_of_lt (by omega)]
  exact cast32 right (by unfold Fits; omega)

theorem literal (read : Amount get x a) (fit : Fits a) (b : UInt64) :
    ∃ t, Eval get (shift32 x b) t ((IR.Bin.shr.eval a b).toNat) := by
  unfold shift32
  dsimp only
  split
  · rename_i smallCount
    exact ⟨.u32, shr32 read fit smallCount (eval_literal (by
      change 0 ≤ ((b.toNat % 64 : Nat) : Int) ∧ _ ≤ 2147483647
      omega))⟩
  · rename_i large
    rw [WordNarrow.shift_zero fit (by omega)]
    exact ⟨.u64, eval_literal (word_range 0)⟩

private theorem choose (extreme bounded : Bool) (cmp : Cmp) (lhs : Amount get x a) (rhs : Amount get y b)
    (first : Amount get yes c) (last : Amount get no d) (ha : Fits a) (hb : Fits b)
    (arms : bounded → Fits c ∧ Fits d) :
    Amount get (choice32 extreme bounded cmp x y yes no) (if cmp.eval a b then c else d) := by
  have test : Test get (compare cmp (small x) (small y)) (cmp.eval a b) := by
    unfold Test ScalarC.Workers.compare
    rw [eval_binary _ (cast32 lhs ha) (cast32 rhs hb)]
    cases cmp <;> simp [binary,common_self,show CType.u32.promote = .u32 from rfl,convert32 ha,convert32 hb,
      IR.Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_inj]
    apply congrArg truth
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Int.ofNat_inj,UInt64.toNat_inj]
  have choice : Amount get (.wordSelect (compare cmp (small x) (small y)) yes no)
      (if cmp.eval a b then c else d) :=
    ⟨.u64, choose_eval test first.choose_spec last.choose_spec⟩
  cases bounded
  · exact choice
  obtain ⟨hc,hd⟩ := arms rfl
  cases extreme
  · exact ⟨.u32, cast32 choice (by split <;> assumption)⟩
  refine ⟨.u32,?_⟩
  have l := cast32 first hc
  have r := cast32 last hd
  have type32 (z : Expr) : (small z).type get = some .u32 := rfl
  simp only [Eval,choice32,↓reduceIte]
  rw [Expr.eval,type32,type32,test]
  cases cmp.eval a b <;> simp [l,r,truth,converted,show CType.u32.common .u32 = .u32 from rfl,convert32 hc,convert32 hd]

variable {q : CheckedProc} {pc : Nat} {slots : Slots} {plan : StoredWord.Plan q}

def BoundedBy (bound : Arg → Option Nat) (slots : Slots) :=
  ∀ {arg cap v}, bound arg = some cap → readArg slots arg = .ok v → v.toNat ≤ cap

abbrev Bounded (plan : StoredWord.Plan q) (pc : Nat) := BoundedBy (plan.upper? pc)

theorem below (upper : BoundedBy cap slots)
    (bound : (cap arg).any (· < limit)) (got : readArg slots arg = .ok v) : v.toNat < limit := by
  cases found : cap arg <;> simp [found] at bound
  exact Nat.lt_of_le_of_lt (upper found got) bound

private theorem allowed {b : Bool} {res : Option α} (done : (do guard b; res) = some v) :
    b = true ∧ res = some v := by
  cases b
  · contradiction
  · exact ⟨rfl,done⟩

variable {result : UInt64} {f : Formula} {w : Worker} {addr : Address} {store : Store}

theorem narrow_eval_with (upper : BoundedBy cap slots) (args : Operands homes get slots f)
    (checked : f.narrowWith cap homes = some e) (found : value slots f = .ok result) :
    ∃ t, Eval get e t result.toNat := by
  cases f with
  | word x => contradiction
  | zeros side x =>
    cases side <;> try contradiction
    obtain ⟨h,c⟩ := allowed checked
    obtain ⟨_,read,eq⟩ := Option.bind_eq_some.mp c
    cases eq
    obtain ⟨_,got,eq⟩ := Result.bind_ok found
    cases eq
    exact ⟨.u64, from32 (args _ (.head _) read got) (below upper h got)⟩
  | binary op x y =>
    obtain ⟨u,got,eq⟩ := Result.bind_ok found
    obtain ⟨v,read,eq⟩ := Result.bind_ok eq
    cases eq
    by_cases pick : LowWord.bitwise32 (fun arg => (cap arg).any (· < 2^32)) op x y
    · simp only [Formula.narrowWith, pick, ↓reduceIte] at checked
      obtain ⟨_,lhs,c⟩ := Option.bind_eq_some.mp checked
      obtain ⟨_,rhs,eq⟩ := Option.bind_eq_some.mp c
      cases eq
      obtain ⟨_,a⟩ := args _ (.head _) lhs got
      obtain ⟨_,b⟩ := args _ (.tail _ (.head _)) rhs read
      obtain ⟨ok,fit⟩ := LowWord.bitwise32_fits pick (fun h => below upper h got) (fun h => below upper h read)
      exact ⟨.u32,LowBits.full (LowBits.modular (LowBits.cast a) (LowBits.cast b) ok) fit⟩
    simp only [Formula.narrowWith, pick, Bool.false_eq_true, ↓reduceIte] at checked
    cases op <;> try contradiction
    cases y with
    | lit k =>
      cases read
      obtain ⟨h,c⟩ := allowed checked
      obtain ⟨_,lhs,eq⟩ := Option.bind_eq_some.mp c
      cases eq
      exact literal (args _ (.head _) lhs got) (below upper h got) _
    | reg i =>
      obtain ⟨h,c⟩ := allowed checked
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      have smallCount := below upper hb read
      obtain ⟨_,lhs,c⟩ := Option.bind_eq_some.mp c
      obtain ⟨_,rhs,eq⟩ := Option.bind_eq_some.mp c
      cases eq
      exact ⟨.u32,bounded_shift (args _ (.head _) lhs got) (args _ (.tail _ (.head _)) rhs read)
        (below upper ha got) smallCount⟩
  | select op x y t n =>
    obtain ⟨_,a,got⟩ := Result.bind_ok found
    obtain ⟨_,b,got⟩ := Result.bind_ok got
    obtain ⟨_,u,got⟩ := Result.bind_ok got
    obtain ⟨_,v,got⟩ := Result.bind_ok got
    cases got
    obtain ⟨h,c⟩ := allowed checked
    obtain ⟨_,hx,c⟩ := Option.bind_eq_some.mp c
    obtain ⟨_,hy,c⟩ := Option.bind_eq_some.mp c
    obtain ⟨_,ht,c⟩ := Option.bind_eq_some.mp c
    obtain ⟨_,hn,eq⟩ := Option.bind_eq_some.mp c
    cases eq
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    refine choose _ _ op ?_ ?_ ?_ ?_ (below upper left a) (below upper right b) ?_
    · exact args _ (by simp [Formula.args]) hx a
    · exact args _ (by simp [Formula.args]) hy b
    · exact args _ (by simp [Formula.args]) ht u
    · exact args _ (by simp [Formula.args]) hn v
    · intro arms
      obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp arms
      exact ⟨below upper hp u, below upper hq v⟩

theorem narrow_eval_of (upper : Bounded plan pc slots) (args : Operands homes get slots f)
    (checked : f.narrowAt plan pc homes = some e) (found : value slots f = .ok result) :
    ∃ t, Eval get e t result.toNat :=
  narrow_eval_with upper args checked found

theorem small_mask (bound : LowWord.smallMask arg) (read : readArg slots arg = .ok value_) :
    value_.toNat < 2^32 := by
  cases arg with
  | reg => contradiction
  | lit n =>
    cases read
    exact of_decide_eq_true bound

theorem mask_eval_of (args : Operands homes get slots f) (checked : f.mask32At homes = some e)
    (found : value slots f = .ok result) : Eval get e .u32 result.toNat := by
  unfold Formula.mask32At at checked
  split at checked <;> try contradiction
  obtain ⟨ok,rest⟩ := allowed checked
  obtain ⟨_,left,c⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,right,eq⟩ := Option.bind_eq_some.mp c
  cases eq
  obtain ⟨_,a,more⟩ := Result.bind_ok found
  obtain ⟨_,b,eq⟩ := Result.bind_ok more
  cases eq
  obtain ⟨_,valX⟩ := args _ (.head _) left a
  obtain ⟨_,valY⟩ := args _ (.tail _ (.head _)) right b
  apply LowBits.mask valX valY
  rcases Bool.or_eq_true_iff.mp ok with small | small
  · exact .inl (small_mask small a)
  · exact .inr (small_mask small b)

theorem exact_expr (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (live : Aligned w addr store slots) (typed : f.typed w) (checked : f.narrow plan pc w = some e)
    (found : value slots f = .ok result) :
    ∃ t, Eval ((State.mk store temps).lookup addr) e t result.toNat :=
  narrow_eval_of (plan.upper_on_visit visit) (fun _ h _ _ read val => ⟨_,arg_value live (typed _ h) read val⟩) checked found

theorem mask_eval (live : Aligned w addr store slots) (typed : f.typed w) (checked : f.mask32 w = some e)
    (found : value slots f = .ok result) : Eval ((State.mk store temps).lookup addr) e .u32 result.toNat :=
  mask_eval_of (fun _ h _ _ read val => ⟨_,arg_value live (typed _ h) read val⟩) checked found

theorem rendered_of (upper : ∀ plan : StoredWord.Plan q, Bounded plan pc slots)
    (wide : OperandValues homes get slots f) (raw : Operands physical get slots f)
    (rule : ScalarC.Workers.Rendered q pc homes physical f e) (found : value slots f = .ok result) :
    Amount get e result := by
  cases rule with
  | ordinary text => exact formula_eval_of wide text found
  | blended expr => exact ⟨.u64,blend_eval_of wide expr found⟩
  | masked mask => exact ⟨.u32,mask_eval_of raw mask found⟩
  | narrow plan expr => exact narrow_eval_of (upper plan) raw expr found

theorem target_eval (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (live : Aligned w addr store slots) (typed : f.typed w) (checked : Target q pc w f e)
    (found : value slots f = .ok result) : ∃ t, Eval ((State.mk store temps).lookup addr) e t result.toNat := by
  have read : OperandValues (ScalarC.Workers.layout w) ((State.mk store temps).lookup addr) slots f :=
    fun _ h _ _ term val => arg_value live (typed _ h) term val
  exact rendered_of (fun plan => plan.upper_on_visit visit) read (fun _ h _ _ term val => ⟨.u64,read _ h term val⟩) checked found

end ViveProofs.Renderer.Words.Narrow
