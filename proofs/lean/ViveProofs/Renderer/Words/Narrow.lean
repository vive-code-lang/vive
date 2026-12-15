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

private theorem from32 (s : Vive.BitEnd) (read : Amount get x a) (fit : Fits a) :
    WordVal get (.wordCount (.from32 s) x) (s.count a) := by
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

private def laneMax : UInt64 := 4294967295

private def clipped (a : UInt64) := if IR.Cmp.eval .lt laneMax a then laneMax else a

private theorem clipped_fits (a : UInt64) : Fits (clipped a) := by
  unfold clipped
  split
  · decide
  · rename_i h
    simp [IR.Cmp.eval, UInt64.lt_iff_toNat_lt, laneMax] at h
    unfold Fits; omega

private theorem clipped_left (h : Fits b) : IR.Cmp.eval .lt (clipped a) b = IR.Cmp.eval .lt a b := by
  unfold clipped
  split
  · rename_i high
    simp [IR.Cmp.eval, UInt64.lt_iff_toNat_lt, laneMax] at high ⊢
    unfold Fits at h
    omega
  · rfl

private theorem clipped_right (h : a.toNat < 2^32 - 1) : IR.Cmp.eval .lt a (clipped b) = IR.Cmp.eval .lt a b := by
  unfold clipped
  split
  · rename_i high
    simp [IR.Cmp.eval, UInt64.lt_iff_toNat_lt, laneMax] at high ⊢
    omega
  · rfl

private theorem clipped_value (read : Amount get x a) :
    Eval get (small (clippedLimit x)) .u32 (clipped a).toNat := by
  let word := Expr.cast .u64 x
  let zero := Expr.literal .int 0
  let high := Expr.binary .shr word (.literal .int 32)
  let flag := Expr.binary .ne high zero
  let mask := Expr.binary .sub zero flag
  let over := IR.Cmp.eval .lt laneMax a
  have w : WordVal get word a := by
    obtain ⟨_, h⟩ := read
    simp only [WordVal, Eval, word, Expr.eval, h]
    simp [converted, word_cast]
  have z : Eval get zero .int 0 := eval_literal (by decide)
  have shift : WordVal get high (a >>> 32) := by
    unfold WordVal Eval high
    rw [eval_binary _ w (eval_literal (t := .int) (n := 32) (by decide))]
    exact shr a 32
  have test : Test get flag over := by
    unfold Test flag
    rw [eval_binary _ shift z]
    have eq : (((a >>> 32).toNat : Int) != 0) = over := by
      apply Bool.eq_iff_iff.mpr
      simp [over,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,laneMax]
      omega
    simp only [binary,show CType.u64.common .int = .u64 from rfl, word_cast, show CType.u64.convert 0 = 0 by decide]
    rw [eq]
  have sign : Eval get mask .int (if over then -1 else 0) := by
    unfold Eval mask
    rw [Expr.eval,z,test]
    cases over <;> rfl
  have both : WordVal get (.binary .bor word mask) (a ||| (if over then -1 else 0)) := by
    unfold WordVal Eval
    rw [eval_binary _ w sign]
    cases over
    · exact bor a 0
    · have maskEq : CType.u64.convert (-1) = CType.u64.convert (-1:UInt64).toNat := by decide
      have same := bor a (-1)
      simp only [binary,show CType.u64.common .u64 = .u64 from rfl,number] at same
      simp only [binary,show CType.u64.common .int = .u64 from rfl,maskEq,↓reduceIte]
      exact same
  change Eval get (small (.binary .bor word mask)) .u32 (if over then laneMax else a).toNat
  rw [small, Eval, Expr.eval, both]
  cases h : over
  · have ok : Fits a := by
      simp [over,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,laneMax] at h
      unfold Fits; omega
    simp [converted,convert32 ok]
  · simp [converted, laneMax]
    decide

private theorem choose (extreme bounded : Bool) (cmp : Cmp)
    (lhs : Eval get (small x) .u32 a.toNat) (rhs : Eval get (small y) .u32 b.toNat)
    (first : Amount get yes c) (last : Amount get no d) (ha : Fits a) (hb : Fits b)
    (arms : bounded → Fits c ∧ Fits d) :
    Amount get (choice32 extreme bounded cmp x y yes no) (if cmp.eval a b then c else d) := by
  have test : Test get (compare cmp (small x) (small y)) (cmp.eval a b) := by
    unfold Test ScalarC.Workers.compare
    rw [eval_binary _ lhs rhs]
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
    (checked : f.narrowWith cap homes wideChoice = some e) (found : value slots f = .ok result) :
    ∃ t, Eval get e t result.toNat := by
  cases f with
  | word x => contradiction
  | zeros side x =>
    obtain ⟨h,c⟩ := allowed checked
    obtain ⟨_,read,eq⟩ := Option.bind_eq_some.mp c
    cases eq
    obtain ⟨_,got,eq⟩ := Result.bind_ok found
    cases eq
    exact ⟨.u64, from32 side (args _ (.head _) read got) (below upper h got)⟩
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
    obtain ⟨uv,u,got⟩ := Result.bind_ok got
    obtain ⟨vv,v,got⟩ := Result.bind_ok got
    cases got
    simp only [Formula.narrowWith] at checked
    obtain ⟨_,hx,c⟩ := Option.bind_eq_some.mp checked
    obtain ⟨_,hy,c⟩ := Option.bind_eq_some.mp c
    obtain ⟨_,ht,c⟩ := Option.bind_eq_some.mp c
    obtain ⟨_,hn,eq⟩ := Option.bind_eq_some.mp c
    have lhs := args _ (by simp [Formula.args]) hx a
    have rhs := args _ (by simp [Formula.args]) hy b
    have first := args _ (by simp [Formula.args]) ht u
    have last := args _ (by simp [Formula.args]) hn v
    have arms : (!wideChoice && ((cap t).any (· < 2^32) && (cap n).any (· < 2^32))) → Fits uv ∧ Fits vv := by
      intro wide
      have h := (Bool.and_eq_true_iff.mp wide).2
      obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨below upper hp u, below upper hq v⟩
    split at eq
    · rename_i both
      cases eq
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
      have ha := below upper left a
      have hb := below upper right b
      exact choose _ _ op (cast32 lhs ha) (cast32 rhs hb) first last ha hb arms
    split at eq
    · rename_i clip
      obtain ⟨cmp,h⟩ := Bool.and_eq_true_iff.mp clip
      have : op = .lt := beq_iff_eq.mp cmp
      subst op; cases eq
      have fit := below upper h b
      rw [←clipped_left fit]
      exact choose _ _ _ (clipped_value lhs) (cast32 rhs fit) first last (clipped_fits _) fit arms
    split at eq
    · rename_i clip
      obtain ⟨cmp,h⟩ := Bool.and_eq_true_iff.mp clip
      have : op = .lt := beq_iff_eq.mp cmp
      subst op; cases eq
      have fit := below upper h a
      rw [←clipped_right fit]
      have hf : _ < 2^32 := Nat.lt_trans fit (by decide)
      exact choose _ _ _ (cast32 lhs hf) (clipped_value rhs) first last hf (clipped_fits _) arms
    contradiction

theorem narrow_eval_of (upper : Bounded plan pc slots) (args : Operands homes get slots f)
    (checked : f.narrowAt plan pc homes wideChoice = some e) (found : value slots f = .ok result) :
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
  | expanded expr => exact ⟨.u64,expanded_eval_of wide expr found⟩
  | masked mask => exact ⟨.u32,mask_eval_of raw mask found⟩
  | narrow plan expr => exact narrow_eval_of (upper plan) raw expr found

theorem target_eval (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (live : Aligned w addr store slots) (typed : f.typed w) (checked : Target q pc w f e)
    (found : value slots f = .ok result) : ∃ t, Eval ((State.mk store temps).lookup addr) e t result.toNat := by
  have read : OperandValues (ScalarC.Workers.layout w) ((State.mk store temps).lookup addr) slots f :=
    fun _ h _ _ term val => arg_value live (typed _ h) term val
  exact rendered_of (fun plan => plan.upper_on_visit visit) read (fun _ h _ _ term val => ⟨.u64,read _ h term val⟩) checked found

end ViveProofs.Renderer.Words.Narrow
