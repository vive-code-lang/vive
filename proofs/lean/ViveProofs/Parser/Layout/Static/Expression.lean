-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Mask
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Parser.State
import ViveProofs.Parser.Priority

/-! Static rows publish integers. Each selected operation is checked at its
    integer width. Boolean operators may omit the right operand. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Core (IntRep)
open Frame.StaticWord (checked eval plan unary binary calculate call checkRep integer? unaryHint dataHint callHint callContext callOperand applyCall)

def Fits (n : Int) := 0 ≤ n ∧ n < UInt64.size

private theorem checked_iff : checked path site n = .ok v ↔ Fits n ∧ n = v := by
  simp only [checked,Fits,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all only [Except.ok.injEq,failAt,reduceCtorEq,true_and,false_and]

def FitsRep (rep : IntRep) (n : Int) := rep.lower ≤ n ∧ n ≤ rep.upper

private theorem checkRep_iff : checkRep path site r n = .ok v ↔ FitsRep r n ∧ n = v := by
  by_cases word : r = ⟨false,.u64⟩
  · subst r
    simp only [checkRep,beq_self_eq_true,↓reduceIte,checked_iff,Fits,FitsRep]
    change (0 ≤ n ∧ n < 18446744073709551616) ∧ n = v ↔ (0 ≤ n ∧ n ≤ 18446744073709551615) ∧ n = v
    omega
  simp only [checkRep,FitsRep,beq_iff_eq,if_neg word,Bool.and_eq_true,decide_eq_true_eq]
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
        | floating | parameter | query => contradiction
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

def LengthName (e : Expr) (name : Token) :=
  ∃ t key, e = .field t key ∧ key.text = "len" ∧ Frame.catalogName? t = some name

private theorem lengthName_iff : Frame.StaticWord.lengthName? e = some name ↔ LengthName e name := by
  constructor
  · intro h
    unfold Frame.StaticWord.lengthName? at h
    split at h <;> try contradiction
    rename_i t key
    split at h <;> try contradiction
    rename_i test
    exact ⟨t,key,rfl,eq_of_beq test,h⟩
  · rintro ⟨t,key,rfl,mark,valid⟩
    simp [Frame.StaticWord.lengthName?,mark,valid]

def Property (books : Frame.DeclarationFamily.BookSource) (e : Expr) (v : Int) :=
  (∃ name codes group, LengthName e name ∧ books.get = .ok codes ∧ codes.groupAt? name = some group ∧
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
      cases found : codes.groupAt? name <;> simp [found,bind,Except.bind,pure,Except.pure]

open CoreSyntax.Types (Each each_iff)
open Frame.StaticWord (applyWord includes inputHint memberLimit)

private theorem memberLimit_iff : memberLimit path op e r value = .ok v ↔
    value = .ok v ∧ (op.text = "in []" → FitsRep r v) := by
  by_cases h : op.text = "in []" <;> simp [memberLimit,h,bind_result,checkRep_iff]

def ByteMember (x : Int) (e : Expr) (v : Int) :=
  ∃ (t : Token) (bytes : Array UInt8), e = .name t ∧ Grammar.ByteLiterals.Literal t.text bytes.toList ∧
    (if x ∈ bytes.toList.map (fun b => (b.toNat : Int)) then 1 else 0) = v

private theorem byteMember_iff : Frame.StaticWord.byteMember path x e = .ok v ↔ ByteMember x e v := by
  unfold Frame.StaticWord.byteMember ByteMember
  simp only [← Grammar.ByteLiterals.decode_iff]
  split
  · rename_i t
    cases h : Vive.Core.ByteLiterals.decode t.text with
    | error _ => simp [h,failAt]
    | ok bytes =>
      have match_ : bytes.any (fun b => (b.toNat : Int) == x) = true ↔
          x ∈ bytes.toList.map (fun b => (b.toNat : Int)) := by
        rw [← Array.any_toList]
        simp only [List.any_eq_true,beq_iff_eq,List.mem_map]
      simp [h,pure,Except.pure,match_]
  · simp_all [failAt]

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
  if let some r := integer? op.text then
    ∃ h : n = 1, child ⟨0,by omega⟩ v ∧ FitsRep r v
  else if h : op.text = "if word" ∧ n = 3 then
    ∃ x, child ⟨0,by omega⟩ x ∧ (if x = 0 then child ⟨2,by omega⟩ v else child ⟨1,by omega⟩ v)
  else if Frame.extremum op.text then
    ∃ (h : n = 2) (a b : Int), child ⟨0,by omega⟩ a ∧ child ⟨1,by omega⟩ b ∧
      (if op.text = "min" then min a b else max a b) = v
  else ∃ xs b, Each child (List.finRange n) xs ∧ Included op.text xs b ∧ (if b then 1 else 0) = v

private theorem applied_iff {read : Fin n → Except String Int} {child : Fin n → Int → Prop}
    (val : ∀ i w, read i = .ok w ↔ child i w) :
    applyWord path op n read = .ok v ↔ Applied op n child v := by
  unfold applyWord Applied
  cases integer? op.text
  case some r => by_cases one : n = 1 <;> simp [one,bind_result,val,checkRep_iff,failAt]
  simp only
  split
  · rw [bind_result]
    refine exists_congr fun x => and_congr (val _ _) ?_
    simp only [beq_iff_eq]
    split <;> exact val _ _
  split
  · by_cases two : n = 2 <;> simp [two,bind_result,val,pure,Except.pure,failAt,exists_and_left]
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

def hint : Expr → Frame.StaticWord.Hint
  | .literal .. | .boolean .. => .literal false
  | .unary op e => unaryHint op e (hint e)
  | .binary op a b =>
    if (IntegerOp.parse? op.text).isSome then dataHint op (hint a) (hint b) else .literal false
  | .call op args => callHint op args.size (fun i => hint (callOperand op args[i.val]))
  | e => .literal ((Frame.StaticWord.endpoint? e).any (· < 0))
termination_by e => sizeOf e
decreasing_by all_goals first | decreasing_tactic | exact smaller

private theorem child (f : Fin n → Frame.StaticWord.Plan) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

theorem plan_hint : (plan books path e).hint = hint e := by
  induction e using Frame.StaticWord.plan.induct with
  | case1 | case2 => rw [plan,hint]
  | case3 op x ih => rw [plan,hint]; simp only [unary,ih]
  | case4 op x y a b => rw [plan,hint]; simp only [binary,a,b]
  | case5 op args ih => rw [plan,hint]; simp only [call,child,ih]
  | case6 e a b c d f => rw [Frame.StaticWord.plan.eq_6 _ _ _ a b c d f,hint.eq_6 _ a b c d f]

def EvaluatesIn (books : Frame.DeclarationFamily.BookSource) (path : String)
    (context : Option IntRep) : Expr → Int → Prop
  | .literal _ n,v => FitsRep (context.getD ⟨false,.u64⟩) n ∧ (n:Int) = v
  | .boolean _ b,v => (if b then 1 else 0) = v
  | .unary op e,v =>
    ∃ r, (hint (.unary op e)).resolve path op context = .ok r ∧
    ∃ x, EvaluatesIn books path (if op.text == "!" || Frame.negativeAtom (.unary op e) then none else some r) e x ∧
      if op.text = "!" then (if x = 0 then 1 else 0) = v
      else if op.text = "~" then (if r.signed then -1 else r.upper) - x = v
      else op.text = "-" ∧ FitsRep r (-x) ∧ -x = v
  | .binary op lhs rhs,v =>
    ∃ r, (dataHint op (hint lhs) (hint rhs)).resolve path op (if (IntegerOp.parse? op.text).isSome then context else none) = .ok r ∧
    ∃ x, EvaluatesIn books path (some r) lhs x ∧
      if op.text = "&&" ∧ x = 0 then 0 = v
      else if op.text = "||" ∧ x ≠ 0 then 1 = v
      else ∃ y, EvaluatesIn books path (if (IntegerOp.shift? op.text).isSome then none else some r) rhs y ∧
        IntegerConstant.evaluate path op x y r.signed r.width = .ok v ∧ FitsRep r v
  | .call op args,v =>
    let widths := fun (i : Fin args.size) => hint (callOperand op args[i.val])
    ∃ r, (inputHint op args widths (hint (.call op args))).resolve path op context = .ok r ∧
      let child := fun (i : Fin args.size) z =>
        EvaluatesIn books path (callContext op r i) (callOperand op args[i.val]) z ∧ (op.text = "in []" → FitsRep r z)
      if op.text = "maskof" then Mask.Value books args child v
      else if h : op.text = "in bytes" ∧ args.size = 2 then
        ∃ x, child ⟨0, by omega⟩ x ∧ ByteMember x args[1] v
      else Applied op args.size child v
  | e,v => Property books e v ∧ FitsRep (context.getD ⟨v < 0,.u64⟩) v
termination_by e _ => sizeOf e
decreasing_by all_goals first | decreasing_tactic | exact smaller

theorem evalIn_iff : (plan books path e).run ctx = .ok v ↔ EvaluatesIn books path ctx e v := by
  induction e using Frame.StaticWord.plan.induct generalizing ctx v with
  | case1 => rw [plan,EvaluatesIn]; exact checkRep_iff
  | case2 => simp only [plan,EvaluatesIn,pure,Except.pure,Except.ok.injEq]
  | case3 op e ih =>
    rw [plan,EvaluatesIn,hint]
    simp only [unary,plan_hint]
    rw [bind_result]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [bind_result]
    refine exists_congr fun x => and_congr ih ?_
    by_cases neg : op.text = "!"
    · simp only [beq_iff_eq,neg,↓reduceIte,pure,Except.pure,Except.ok.injEq]
    by_cases inv : op.text = "~"
    · simp [inv,pure,Except.pure,bind,Except.bind]
    · by_cases minus : op.text = "-" <;> simp [neg,inv,minus,checkRep_iff,failAt]
  | case4 op a b left right =>
    rw [plan,EvaluatesIn]
    simp only [binary,plan_hint]
    rw [bind_result]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [calculate,bind_result]
    refine exists_congr fun x => and_congr left ?_
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    split
    · simp only [pure,Except.pure,Except.ok.injEq]
    simp only [pure_bind]
    split
    · simp only [pure,Except.pure,Except.ok.injEq]
    rw [bind_result]
    refine exists_congr fun y => and_congr right ?_
    cases IntegerConstant.evaluate path op x y r.signed r.width <;>
      simp only [checkRep_iff,failAt,reduceCtorEq,Except.ok.injEq,false_and]
    constructor <;> rintro ⟨a,b⟩ <;> subst v <;> simp_all
  | case5 op args ih =>
    rw [plan,EvaluatesIn,hint]
    simp only [call,child,plan_hint]
    rw [bind_result]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    have input (i : Fin args.size) (z : Int) :
        memberLimit path op args[i.val] r ((plan books path (callOperand op args[i.val])).run (callContext op r i)) = .ok z ↔
          EvaluatesIn books path (callContext op r i) (callOperand op args[i.val]) z ∧ (op.text = "in []" → FitsRep r z) :=
      memberLimit_iff.trans (and_congr_left fun _ => ih i)
    simp only [applyCall,beq_iff_eq]
    split
    · exact Mask.value_iff input
    split
    · rw [bind_result]
      exact exists_congr fun _ => and_congr (input ⟨0,by omega⟩ _) byteMember_iff
    · exact applied_iff input
  | case6 e a b c d f =>
    rw [Frame.StaticWord.plan.eq_6 _ _ _ a b c d f,EvaluatesIn.eq_6 _ _ _ _ _ a b c d f,←property_iff]
    cases hit : Frame.StaticWord.property books e with
    | error => simp [hit,failAt]
    | ok n => by_cases same : n = v <;> simp [hit,checkRep_iff,same]

def Evaluates (books : Frame.DeclarationFamily.BookSource) (path : String) (e : Expr) (v : Int) :=
  EvaluatesIn books path none e v ∧ FitsRep (hint e).rep v

theorem eval_iff : eval path e.site (plan books path e) = .ok v ↔ Evaluates books path e v := by
  simp [eval,bind_result,checkRep_iff,evalIn_iff,Evaluates,plan_hint]

theorem Evaluates.fits (h : Evaluates books path e v) : FitsRep (hint e).rep v := h.2

open Total (Result)

private theorem checkRepResult (path site rep n) : Result path (checkRep path site rep n) := by
  unfold checkRep checked
  repeat' first | exact Result.syntaxError _ _ | trivial | split

private theorem resolveResult (h : Frame.StaticWord.Hint) (path op ctx) : Result path (h.resolve path op ctx) := by
  cases h <;> first | trivial | exact Result.syntaxError _ _

private theorem appliedResult {read : Fin n → Except String Int} (ok : ∀ i, Result path (read i)) :
    Result path (applyWord path t n read) := by
  have all_ (xs : List (Fin n)) : Result path (xs.mapM read) := by
    induction xs with
    | nil => trivial
    | cons h t ih =>
      rw [List.mapM_cons]
      exact (ok h).bind (fun _ _ => ih.bind (by intros; trivial))
  unfold applyWord
  cases integer? t.text
  case some r =>
    simp only
    split
    · exact (ok _).bind fun _ _ => checkRepResult ..
    · exact Result.syntaxError _ _
  simp only
  split
  · apply (ok _).bind; intro w _; dsimp only; split <;> exact ok _
  split
  · split
    · exact (ok _).bind fun _ _ => (ok _).bind fun _ _ => by trivial
    · exact Result.syntaxError _ _
  · apply (all_ _).bind; intro xs _; dsimp only
    cases includes t.text xs <;> first | exact Result.syntaxError _ _ | trivial

theorem evalInResult (books path ctx e) : Result path ((plan books path e).run ctx) := by
  induction e using Frame.StaticWord.plan.induct generalizing ctx with
  | case1 => simp only [plan,checkRepResult]
  | case2 => rw [plan]; trivial
  | case3 _ _ arg =>
    rw [plan]
    simp only [unary]
    apply (resolveResult ..).bind
    intro r _
    apply (arg _).bind
    intro n _
    dsimp only
    split
    · trivial
    split
    · trivial
    split <;> first | exact checkRepResult .. | exact Result.syntaxError _ _
  | case4 op a b left right =>
    rw [plan]
    simp only [binary]
    apply (resolveResult ..).bind
    intro r _
    unfold calculate
    apply (left _).bind
    intro x _
    dsimp only
    split
    · trivial
    simp only [pure_bind]
    split
    · trivial
    apply (right _).bind
    intro y _
    dsimp only
    split <;> first | exact checkRepResult .. | exact Result.syntaxError _ _
  | case5 op args ih =>
    rw [plan]
    simp only [call,child]
    apply (resolveResult ..).bind
    intro r _
    have input (i : Fin args.size) :
        Result path (memberLimit path op args[i.val] r ((plan books path (callOperand op args[i.val])).run (callContext op r i))) := by
      unfold memberLimit
      split
      · exact (ih i _).bind fun _ _ => checkRepResult ..
      · exact ih i _
    unfold applyCall
    split
    · exact Mask.result input
    split
    · apply (input ⟨0,by omega⟩).bind
      intro x _
      unfold Frame.StaticWord.byteMember
      split
      · split <;> first | exact Result.syntaxError _ _ | trivial
      · exact Result.syntaxError _ _
    · exact appliedResult input
  | case6 e a b c d f =>
    rw [Frame.StaticWord.plan.eq_6 _ _ _ a b c d f]
    dsimp only
    split <;> first | exact checkRepResult .. | exact Result.syntaxError _ _

theorem evalResult (books path e) : Result path (eval path e.site (plan books path e)) :=
  (evalInResult books path none e).bind fun _ _ => checkRepResult ..

end ViveProofs.Parser.Layout.Static
