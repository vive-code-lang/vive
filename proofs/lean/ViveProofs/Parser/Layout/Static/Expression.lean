-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Mask
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Parser.Infix

/-! A selected operand must be a word. Boolean operators may omit the
    right operand. Ordinary binary arithmetic uses the unsigned rules. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (checked eval callOperand applyCall)

def Fits (n : Int) := 0 ≤ n ∧ n < UInt64.size

private theorem checked_iff : checked path site n = .ok v ↔ Fits n ∧ n = v := by
  simp only [checked,Fits,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all only [Except.ok.injEq,failAt,reduceCtorEq,true_and,false_and]

/-- A dotted path may refer only to a built-in type and a numeric
    member whose resolved endpoint is an integer. -/
def Member (e : Expr) (value : Int) :=
  ∃ owner key root fields kind, e = .field owner key ∧ Frame.fieldPath owner = (.name root,fields) ∧
    NumericMember.named? key.text = some kind ∧
    Frame.scalarMember? Vive.Core.TypeExpr.builtinAtom (".".intercalate (root.text :: fields)) kind = some (.integer value)

private theorem member_iff : Frame.StaticWord.endpoint? e = some v ↔ Member e v := by
  constructor
  · intro hit
    unfold Frame.StaticWord.endpoint? at hit
    split at hit
    next owner key =>
      split at hit
      next root fields names =>
        simp only [bind,Option.bind_eq_some] at hit
        obtain ⟨k,kind,m,made,ok⟩ := hit
        cases m with
        | integer n => cases Option.some.inj ok; exact ⟨owner,key,root,fields,k,rfl,names,kind,made⟩
        | floating => contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨owner,key,root,fields,k,rfl,names,kind,made⟩
    simp [Frame.StaticWord.endpoint?,names,kind,made]

/-- A literal has one-byte stride. Its length counts decoded bytes,
    including raw hexadecimal escapes and multibyte UTF-8 characters. -/
def ByteProperty (base : Expr) (key : String) (n : Nat) :=
  ∃ t bytes, base = .name t ∧ Vive.Core.ByteLiterals.quoted t.text ∧ (key = "len" ∨ key = "stride") ∧
    Grammar.ByteLiterals.Literal t.text bytes ∧ n = if key = "len" then bytes.length else 1

theorem byteProperty_iff : Frame.byteLiteralProperty? base key = .ok (some n) ↔ ByteProperty base key n := by
  constructor
  · intro h
    unfold Frame.byteLiteralProperty? at h
    split at h
    · rename_i t
      by_cases prop : Vive.Core.ByteLiterals.quoted t.text ∧ (key = "len" ∨ key = "stride")
      · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,if_pos prop,pure_bind] at h
        obtain ⟨bs,read,eq⟩ := Vive.Core.Result.bind_ok h
        refine ⟨t,_,rfl,prop.1,prop.2,Grammar.ByteLiterals.decode_iff.mp read,?_⟩
        simpa using (Option.some.inj (Except.ok.inj eq)).symm
      · simp [prop,pure,Except.pure] at h
    · cases h
  · rintro ⟨t,bytes,rfl,quote,key_,lit,rfl⟩
    have read := (Grammar.ByteLiterals.decode_iff (bytes:=bytes.toArray)).mpr lit
    simp [Frame.byteLiteralProperty?,quote,key_,read,pure,Except.pure,bind,Except.bind]

def ConstantProperty (e : Expr) (v : Int) :=
  Member e v ∨ (¬ ∃ m, Member e m) ∧
    ∃ owner key n, e = .field owner key ∧ ByteProperty owner key.text n ∧ Int.ofNat n = v

private theorem constantProperty_iff : Frame.StaticWord.constantProperty e = .ok v ↔ ConstantProperty e v := by
  unfold Frame.StaticWord.constantProperty ConstantProperty
  simp only [←member_iff,←byteProperty_iff]
  cases hit : Frame.StaticWord.endpoint? e
  · simp [pure_bind]
    constructor
    · intro h
      split at h
      · rename_i owner key
        obtain ⟨result,got,h⟩ := Vive.Core.Result.bind_ok h
        cases result with
        | none => contradiction
        | some n => exact ⟨owner,key,rfl,n,got,Except.ok.inj h⟩
      · contradiction
    · rintro ⟨owner,key,rfl,n,got,rfl⟩
      simp [got,bind,Except.bind,pure,Except.pure]
  · simp [pure,Except.pure]

def LengthName (e : Expr) (name : String) :=
  ∃ t key, e = .field (.name t) key ∧ key.text = "len" ∧ Vive.Identifier.valid t.text ∧ t.text = name

private theorem lengthName_iff : Frame.StaticWord.lengthName? e = some name ↔ LengthName e name := by
  constructor
  · intro h
    unfold Frame.StaticWord.lengthName? at h
    split at h <;> try contradiction
    rename_i t key
    split at h <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    exact ⟨t,key,rfl,test.1,test.2,Option.some.inj h⟩
  · rintro ⟨t,key,rfl,mark,valid,rfl⟩
    simp [Frame.StaticWord.lengthName?,mark,valid]

def Property (books : Frame.DeclarationFamily.BookSource) (e : Expr) (v : Int) :=
  (∃ name codes group, LengthName e name ∧ books.get = .ok codes ∧ codes.group? name = some group ∧
    Int.ofNat group.members.size = v) ∨
  (¬ ∃ name, LengthName e name) ∧ ConstantProperty e v

private theorem property_iff : Frame.StaticWord.property books e = .ok v ↔ Property books e v := by
  unfold Frame.StaticWord.property Property
  simp only [←lengthName_iff]
  cases Frame.StaticWord.lengthName? e with
  | none => simp [constantProperty_iff]
  | some name =>
    cases books.get with
    | error => simp [bind,Except.bind]
    | ok codes =>
      cases found : codes.group? name <;> simp [found,bind,Except.bind,pure,Except.pure]

open CoreSyntax.Types (Each each_iff)
open Frame.StaticWord (applyWord includes)

def Included (op : String) : List Int → Bool → Prop
  | [],_ => False
  | x :: rest,b =>
    if op = "in []" then (b = true ↔ x ∈ rest)
    else match inclusiveRange? op, rest with
    | some inclusive, [lo,hi] => (b = true ↔ lo ≤ x ∧ (if inclusive then x ≤ hi else x < hi))
    | _,_ => False

private theorem included_iff : includes op xs = some b ↔ Included op xs b := by
  cases xs with
  | nil => simp [includes,Included]
  | cons x rest =>
    simp only [includes,Included,beq_iff_eq]
    split
    · cases b <;> simp
    · cases inclusiveRange? op <;> rcases rest with _ | ⟨lo, _ | ⟨hi, _ | ⟨z,zs⟩⟩⟩ <;> simp
      rename_i inclusive
      cases inclusive <;> cases b <;> simp <;> omega

def Applied (op : Token) (n : Nat) (child : Fin n → Int → Prop) (v : Int) :=
  if h : op.text = "if word" ∧ n = 3 then
    ∃ x, child ⟨0,by omega⟩ x ∧ (if x = 0 then child ⟨2,by omega⟩ v else child ⟨1,by omega⟩ v)
  else ∃ xs b, Each child (List.finRange n) xs ∧ Included op.text xs b ∧ (if b then 1 else 0) = v

private theorem applied_iff {read : Fin n → Except String Int} {child : Fin n → Int → Prop}
    (val : ∀ i w, read i = .ok w ↔ child i w) :
    applyWord path op n read = .ok v ↔ Applied op n child v := by
  unfold applyWord Applied
  split
  · rw [bind_result]
    refine exists_congr fun x => and_congr (val _ _) ?_
    simp only [beq_iff_eq]
    split <;> exact val _ _
  · simp only [bind_result,each_iff,val,←included_iff,exists_and_left]
    apply exists_congr
    intro xs
    apply and_congr_right
    intro _
    cases includes op.text xs <;> simp [failAt,pure,Except.pure]

private theorem smaller {args : Array Expr} {i : Nat} {h : i < args.size} :
    sizeOf (callOperand t (args[i]'h)) < sizeOf (Expr.call t args) := by
  have sm := Array.sizeOf_lt_of_mem (Array.getElem_mem (xs:=args) h)
  exact Nat.lt_of_le_of_lt (Frame.StaticWord.operand_size ..) (Nat.lt_of_lt_of_le sm (by simp))

def Evaluates (books : Frame.DeclarationFamily.BookSource) (path : String) : Expr → Int → Prop
  | .literal _ n,v => Fits n ∧ (n:Int) = v
  | .boolean _ b,v => (if b then 1 else 0) = v
  | .unary op e,v => ∃ x, Evaluates books path e x ∧
      if op.text = "!" then (if x = 0 then 1 else 0) = v
      else if op.text = "~" then (UInt64.size : Int) - 1 - x = v
      else op.text = "-" ∧ Fits (-x) ∧ -x = v
  | .binary op lhs rhs,v => ∃ x, Evaluates books path lhs x ∧
      if op.text = "&&" ∧ x = 0 then 0 = v
      else if op.text = "||" ∧ x ≠ 0 then 1 = v
      else ∃ y, Evaluates books path rhs y ∧ IntegerConstant.evaluate path op x y false = .ok v ∧ Fits v
  | .call op args,v =>
    let child := fun (i : Fin args.size) z => Evaluates books path (callOperand op args[i.val]) z
    if op.text = "maskof" then Mask.Value books args child v else Applied op args.size child v
  | e,v => Property books e v ∧ Fits v
termination_by e _ => sizeOf e
decreasing_by all_goals first | decreasing_tactic | exact smaller

theorem eval_iff : eval books path e = .ok v ↔ Evaluates books path e v := by
  induction e using Frame.StaticWord.eval.induct books generalizing v with
  | case1 => rw [eval,Evaluates]; exact checked_iff
  | case2 => simp only [eval,Evaluates,pure,Except.pure,Except.ok.injEq]
  | case3 op e ih =>
    rw [eval,Evaluates,bind_result]
    refine exists_congr fun x => and_congr ih ?_
    by_cases neg : op.text = "!"
    · simp only [beq_iff_eq,neg,↓reduceIte,pure,Except.pure,Except.ok.injEq]
    by_cases inv : op.text = "~"
    · simp [inv,pure,Except.pure,bind,Except.bind]
    · by_cases minus : op.text = "-" <;> simp [neg,inv,minus,checked_iff,failAt]
  | case4 op a b left right =>
    rw [eval,Evaluates,bind_result]
    refine exists_congr fun x => and_congr left ?_
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    split
    · simp only [pure,Except.pure,Except.ok.injEq]
    simp only [pure_bind]
    split
    · simp only [pure,Except.pure,Except.ok.injEq]
    rw [bind_result]
    refine exists_congr fun y => and_congr right ?_
    cases IntegerConstant.evaluate path op x y false <;>
      simp only [checked_iff,failAt,reduceCtorEq,Except.ok.injEq,false_and]
    constructor <;> rintro ⟨a,b⟩ <;> subst v <;> simp_all
  | case5 op args ih =>
    rw [eval,Evaluates]
    simp only [applyCall,beq_iff_eq]
    split
    · exact Mask.value_iff ih
    · exact applied_iff ih
  | case6 e a b c d f n hit =>
    rw [Frame.StaticWord.eval.eq_6 _ _ _ a b c d f,Evaluates.eq_6 _ _ _ _ a b c d f,←property_iff,hit]
    by_cases same : n = v <;> simp [checked_iff,same]
  | case7 e a b c d f msg hit =>
    rw [Frame.StaticWord.eval.eq_6 _ _ _ a b c d f,Evaluates.eq_6 _ _ _ _ a b c d f,←property_iff,hit]
    simp [failAt]

theorem Evaluates.fits (h : Evaluates books path e v) : Fits v := by
  have zero : Fits 0 := by unfold Fits; decide
  have one : Fits 1 := by unfold Fits; decide
  unfold Evaluates at h
  split at h
  · exact h.2 ▸ h.1
  · rw [←h]; split <;> assumption
  · obtain ⟨_,arg,h⟩ := h
    split at h
    · rw [←h]; split <;> assumption
    split at h
    · have input := Evaluates.fits arg
      unfold Fits at input ⊢
      omega
    · exact h.2.2 ▸ h.2.1
  · obtain ⟨_,_,h⟩ := h
    split at h
    · exact h ▸ zero
    split at h
    · exact h ▸ one
    exact h.choose_spec.2.2
  · rename_i op args
    dsimp only at h
    split at h
    · exact h.fits
    unfold Applied at h
    split at h
    · obtain ⟨x,_,arm⟩ := h
      split at arm <;> exact Evaluates.fits arm
    · obtain ⟨_,_,_,_,rfl⟩ := h
      split <;> assumption
  · exact h.2
termination_by sizeOf e
decreasing_by all_goals subst_vars; first | exact smaller | decreasing_tactic

open Total (Result)

private theorem appliedResult {read : Fin n → Except String Int} (ok : ∀ i, Result path (read i)) :
    Result path (applyWord path t n read) := by
  have all_ (xs : List (Fin n)) : Result path (xs.mapM read) := by
    induction xs with
    | nil => trivial
    | cons h t ih =>
      rw [List.mapM_cons]
      exact (ok h).bind (fun _ _ => ih.bind (by intros; trivial))
  unfold applyWord
  split
  · apply (ok _).bind; intro w _; dsimp only; split <;> exact ok _
  · apply (all_ _).bind; intro xs _; dsimp only
    cases includes t.text xs <;> first | exact Result.syntaxError _ _ | trivial

private theorem checkResult (path site n) : Result path (checked path site n) := by
  unfold checked
  split
  · trivial
  · exact Result.syntaxError _ _

theorem evalResult (books path e) : Result path (eval books path e) := by
  induction e using Frame.StaticWord.eval.induct books with
  | case1 => simp only [eval,checkResult]
  | case2 => rw [eval]; trivial
  | case3 _ _ arg =>
    rw [eval]
    apply arg.bind
    intro n _
    dsimp only
    split
    · trivial
    split
    · trivial
    split <;> first | exact checkResult .. | exact Result.syntaxError _ _
  | case4 _ _ _ left right =>
    rw [eval]
    apply left.bind
    intro x _
    dsimp only
    split
    · trivial
    simp only [pure_bind]
    split
    · trivial
    apply right.bind
    intro y _
    dsimp only
    split <;> first | exact checkResult .. | exact Result.syntaxError _ _
  | case5 _ _ ih =>
    rw [eval,applyCall]
    split
    · exact Mask.result ih
    · exact appliedResult ih
  | case6 e a b c d f _ hit =>
    rw [Frame.StaticWord.eval.eq_6 _ _ _ a b c d f,hit]
    exact checkResult ..
  | case7 e a b c d f msg hit =>
    rw [Frame.StaticWord.eval.eq_6 _ _ _ a b c d f,hit]
    exact Result.syntaxError _ _

end ViveProofs.Parser.Layout.Static
