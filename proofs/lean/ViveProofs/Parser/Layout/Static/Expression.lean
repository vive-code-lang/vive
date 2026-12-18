-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Mask
import ViveProofs.Grammar.ByteLiterals
import ViveProofs.Parser.State
import ViveProofs.Parser.Expression
import ViveProofs.Parser.Priority

/-! Static rows publish integers. Each selected operation is checked at its
    integer width. Boolean operators may omit the right operand. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Vive.Core (IntRep)
open Frame.StaticWord (Integer eval plan unary binary calculate call checkRep unaryHint dataHint callHint callContext callOperand applyCall)

section
open Frame Frame.StaticWord

private theorem value_run (h : Hint) (f : Option Integer → Except String Int) (ctx) :
    (Plan.value h f).run ctx = f ctx := rfl

private theorem binary_hint (scope : Frame.StaticWord.Scope) (path : String) (op : Token) (a b : Plan) :
    (binary scope path op a b).hint =
      if (scope.operator? op).isSome || extremum op.text then dataHint (scope.operator? op) a.hint b.hint else Hint.boolean := rfl

private theorem followed (p : Plan) (ctx : Option Integer) (pending : List Finish) (next : Finish) :
    p.visit ctx (pending ++ [next]) = (p.visit ctx pending >>= next) := by
  induction p generalizing ctx pending with
  | value =>
    simp only [Plan.visit]
    cases pending <;> simp [List.foldlM_append, bind_assoc]
  | link data numeric kind path op a b ih _ =>
    simp only [Plan.visit,bind_assoc]
    apply congrArg
    funext r
    exact ih (some r) (_ :: pending)

theorem binary_run (scope : Frame.StaticWord.Scope) (path : String) (op : Token) (a b : Plan) (ctx : Option Integer) :
    (binary scope path op a b).run ctx = (do
      let kind := scope.operator? op
      let data := dataHint kind a.hint b.hint
      let numeric := kind.isSome || extremum op.text
      let r ← data.resolve path op (if numeric then ctx else none)
      let x ← a.run (some r)
      calculate kind path op b.run r x) := by
  unfold binary Plan.run
  rw [Plan.visit]
  apply congrArg
  funext r
  exact followed a (some r) [] _

theorem plan_binary (scope : Frame.StaticWord.Scope) (path : String) (op : Token) (a b : Expr) :
    plan scope path (.binary op a b) = binary scope path op (plan scope path a) (plan scope path b) :=
  Infix.expression (plan scope path) (fun t _ _ => binary scope path t)
    (fun _ _ _ => by rw [plan]) op a b

end

attribute [local simp] value_run

def FitsRep (rep : IntRep) (n : Int) := rep.lower ≤ n ∧ n ≤ rep.upper

private theorem checkRep_iff : checkRep path site r n = .ok v ↔ FitsRep r n ∧ n = v := by
  unfold checkRep
  simp only [FitsRep,Vive.Core.IntDomain.contains,Vive.Core.IntDomain.full,Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all only [Except.ok.injEq,failAt,reduceCtorEq,true_and,false_and]

private theorem check_iff (t : Integer) :
    t.check path site n = .ok v ↔ t.domain.contains n ∧ n = v := by
  unfold Integer.check
  split <;> simp_all [failAt]

def required (kind : IntegerOp) :=
  (Vive.Core.IntFn.parse? kind.fixedOpcode).bind Vive.Core.Requirements.IntegerLimit.bits?

private theorem limit_eq : Frame.StaticWord.limit? = required := by
  funext kind
  cases kind <;> decide

def Eligible (t : Integer) (limit : Option Vive.Core.Requirements.IntegerLimit) :=
  ∀ d, limit = some d → d.check t.ty = .ok ()

private theorem result_iff (t : Integer) :
    t.result limit path op n = .ok v ↔ Eligible t limit ∧ t.domain.contains n ∧ n = v := by
  unfold Integer.result Eligible
  cases limit with
  | none => simp [check_iff]
  | some d => cases h : d.check t.ty <;> simp [h,check_iff,failAt,bind,Except.bind,pure,Except.pure]

def Computed (kind : Option IntegerOp) (r : Integer) (path : String) (op : Token) (x y v : Int) :=
  (Frame.extremum op.text → r.domain.contains x ∧ r.domain.contains y) ∧
  IntegerConstant.operation kind path op x y r.rep.signed r.rep.width = .ok v ∧
  (kind.isSome → Eligible r (kind.bind required) ∧ r.domain.contains v)

private theorem apply_iff (r : Integer) : r.apply kind path op x y = .ok v ↔ Computed kind r path op x y v := by
  unfold Integer.apply Computed
  rw [limit_eq]
  by_cases legal : Frame.extremum op.text → r.domain.contains x ∧ r.domain.contains y
  · have good : (Frame.extremum op.text && !(r.domain.contains x && r.domain.contains y)) = false := by
      cases h : Frame.extremum op.text
      · rfl
      obtain ⟨left,right⟩ := legal h
      simp [left,right]
    rw [and_iff_right legal]
    simp only [good,Bool.false_eq_true,↓reduceIte,pure_bind]
    cases IntegerConstant.operation kind path op x y r.rep.signed r.rep.width with
    | error _ => simp [failAt]
    | ok n =>
      by_cases num : kind.isSome <;>
        by_cases eq : n = v <;> simp [num,eq,result_iff,pure,Except.pure]
  · have bad : Frame.extremum op.text && !(r.domain.contains x && r.domain.contains y) := by
      cases h : Frame.extremum op.text <;> cases u : r.domain.contains x <;>
        cases v : r.domain.contains y <;> simp_all
    rw [if_pos bad]
    simp [legal,failAt,bind,Except.bind]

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
        obtain ⟨_,read,eq⟩ := Vive.Core.Result.bind_ok h
        obtain ⟨_,lit,rfl⟩ := Grammar.ByteLiterals.measure_iff.mp read
        exact ⟨t,_,rfl,prop.1,prop.2,lit,by simpa using (Option.some.inj (Except.ok.inj eq)).symm⟩
      · simp [prop,pure,Except.pure] at h
    · cases h
  · rintro ⟨t,bytes,rfl,quote,key_,lit,rfl⟩
    have read := (Grammar.ByteLiterals.measure_iff (start := 0)).mpr ⟨_,lit,rfl⟩
    simp [Frame.byteLiteralProperty?,quote,key_,read,pure,Except.pure,bind,Except.bind]

def Property (owner : Expr) (key : Token) (v : Int) : Prop :=
  ∃ n, ByteProperty owner key.text n ∧ Int.ofNat n = v

private theorem property_iff :
    Frame.StaticWord.property owner key = .ok v ↔ Property owner key v := by
  unfold Frame.StaticWord.property Property
  simp only [←byteProperty_iff]
  cases read : Frame.byteLiteralProperty? owner key.text with
  | error => simp [read,bind,Except.bind,pure,Except.pure]
  | ok n => cases n <;> simp [read,bind,Except.bind,pure,Except.pure]

open CoreSyntax.Types (Each each_iff)
open Frame.StaticWord (applyWord includes inputHint argumentLimit)

def InputFits (op : Token) (i : Nat) (r : Integer) (v : Int) : Prop :=
  op.text = "in []" ∨ (op.text = "if word" ∧ i ≠ 0) → r.domain.contains v

private theorem argumentLimit_iff {value : Except String Int} : argumentLimit path op i e r value = .ok v ↔
    value = .ok v ∧ InputFits op i r v := by
  unfold argumentLimit Frame.StaticWord.choiceArm InputFits
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  split <;> simp_all [bind_result,check_iff]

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

def Converted (c : Frame.StaticWord.Conversion) (x v : Int) :=
  if c.raw then
    let n := c.target.rep.decode (Vive.Core.intWord x)
    Eligible c.target (some .unrestricted) ∧ c.target.domain.contains n ∧ n = v
  else c.target.domain.contains x ∧ x = v

private theorem converted_iff (c : Frame.StaticWord.Conversion) :
    c.apply path op x = .ok v ↔ Converted c x v := by
  unfold Frame.StaticWord.Conversion.apply Converted
  split <;> first | exact result_iff _ | exact check_iff _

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

def hint (books : Frame.StaticWord.Scope) : Expr → Frame.StaticWord.Hint
  | .literal .. => .literal false
  | .boolean .. => .boolean
  | .unary op e => unaryHint op e (hint books e)
  | .binary op a b =>
    if (books.operator? op).isSome || Frame.extremum op.text then dataHint (books.operator? op) (hint books a) (hint books b) else .boolean
  | .call op args =>
    match books.conversion? op with
    | some c => .fixed c.target
    | none => callHint op args.size (fun i => hint books (callOperand op args[i.val]))
  | .field _ key => if (EncodingPart.ofName? key.text).isSome then .fixed (.default false) else .literal false
  | _ => .literal false
termination_by e => sizeOf e
decreasing_by all_goals first | decreasing_tactic | exact smaller

private theorem child (f : Fin n → Frame.StaticWord.Plan) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

private theorem noPart (none_ : ∀ part, EncodingPart.ofName? key = some part → False) :
    EncodingPart.ofName? key = none := by
  cases h : EncodingPart.ofName? key with
  | none => rfl
  | some part => exact (none_ part h).elim

theorem plan_hint : (plan books path e).hint = hint books e := by
  induction e using Frame.StaticWord.plan.induct with
  | case1 | case2 => rw [plan,hint]
  | case3 op x ih => rw [plan,hint]; simp only [unary,ih]
  | case4 op x y ih =>
    have a := ih x (by simp_wf; omega)
    have b := ih y (by simp_wf; omega)
    rw [plan_binary,hint]
    simp only [binary_hint,a,b]
  | case5 op args ih =>
    rw [plan, hint]
    simp only [call, child, ih]
    cases books.conversion? op <;> simp only
    split <;> rfl
  | case6 owner key part hit _ => rw [plan,hint,hit]; rfl
  | case7 owner key miss => rw [plan,hint,noPart miss]; rfl
  | case8 e a b c d f g => rw [Frame.StaticWord.plan.eq_7 _ _ _ a b c d f g,hint.eq_7 _ _ a b c d f g]

def EvaluatesIn (books : Frame.StaticWord.Scope) (path : String)
    (context : Option Integer) : Expr → Int → Prop
  | .literal _ n,v => FitsRep ((context.map Integer.rep).getD ⟨false,.u64⟩) n ∧ (n:Int) = v
  | .boolean _ b,v => (if b then 1 else 0) = v
  | .unary op e,v =>
    ∃ r, (hint books (.unary op e)).resolve path op context = .ok r ∧
    ∃ x, EvaluatesIn books path (if op.text == "!" || Frame.integerAtom (.unary op e) then none else some r) e x ∧
      if op.text = "!" then (if x = 0 then 1 else 0) = v
      else if op.text = "~" then
        let n := (if r.rep.signed then -1 else r.rep.upper) - x
        Eligible r (some .unrestricted) ∧ r.domain.contains n ∧ n = v
      else if Frame.integerAtom (.unary op e) then FitsRep r.rep (-x) ∧ -x = v
      else op.text = "-" ∧ Computed (books.operator? op) r path op 0 x v
  | .binary op lhs rhs,v =>
    ∃ r, (dataHint (books.operator? op) (hint books lhs) (hint books rhs)).resolve path op (if (books.operator? op).isSome || Frame.extremum op.text then context else none) = .ok r ∧
    ∃ x, EvaluatesIn books path (some r) lhs x ∧
      if op.text = "&&" ∧ x = 0 then 0 = v
      else if op.text = "||" ∧ x ≠ 0 then 1 = v
      else ∃ y, EvaluatesIn books path (if (books.operator? op).any IntegerOp.shifts then none else some r) rhs y ∧
        Computed (books.operator? op) r path op x y v
  | .call op args,v =>
    match books.conversion? op with
    | some c =>
      ∃ one : args.size = 1,
        let e := callOperand op (args[0]'(by omega))
        c.widthless? (hint books e) = none ∧
        ∃ n, EvaluatesIn books path (c.context (hint books e)) e n ∧ Converted c n v
    | none =>
      let widths := fun (i : Fin args.size) => hint books (callOperand op args[i.val])
      ∃ r, (inputHint books op args widths (hint books (.call op args))).resolve path op context = .ok r ∧
        let child := fun (i : Fin args.size) z =>
          EvaluatesIn books path (callContext op r i) (callOperand op args[i.val]) z ∧ InputFits op i r z
        if op.text = "maskof" ∧ op.isIntrinsic then Mask.Value books args child v
        else if h : op.text = "in bytes" ∧ args.size = 2 then
          ∃ x, child ⟨0, by omega⟩ x ∧ ByteMember x args[1] v
        else Applied op args.size child v
  | .field owner key,v =>
    if let some part := EncodingPart.ofName? key.text then
      let special := Frame.StaticWord.floating? owner
      let ty := special.map Prod.fst <|> (hint books owner).stored?
      ∃ offset width, ty.bind (Frame.encodingWindow? part) = some (offset,width) ∧
        ∃ n, (if let some raw := special then raw.2 = n else EvaluatesIn books path none owner n) ∧
          n / 2^offset % 2^width = v
    else Property owner key v ∧ FitsRep ((context.map Integer.rep).getD ⟨false,.u64⟩) v
  | _,_ => False
termination_by e _ => sizeOf e
decreasing_by all_goals first | decreasing_tactic | exact smaller

attribute [local irreducible] Frame.StaticWord.inputHint Frame.StaticWord.Scope.conversion?

theorem evalIn_iff : (plan books path e).run ctx = .ok v ↔ EvaluatesIn books path ctx e v := by
  induction e using Frame.StaticWord.plan.induct generalizing ctx v with
  | case1 => rw [plan,EvaluatesIn]; exact checkRep_iff
  | case2 => simp only [plan,EvaluatesIn,value_run,pure,Except.pure,Except.ok.injEq]
  | case3 op e ih =>
    rw [plan,EvaluatesIn,hint]
    simp only [unary,plan_hint,value_run]
    rw [bind_result]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [bind_result]
    refine exists_congr fun x => and_congr ih ?_
    by_cases neg : op.text = "!"
    · simp only [beq_iff_eq,neg,↓reduceIte,pure,Except.pure,Except.ok.injEq]
    by_cases inv : op.text = "~"
    · simp [inv,result_iff]
    by_cases atom : Frame.integerAtom (.unary op e) <;>
      by_cases minus : op.text = "-" <;> simp [neg,inv,atom,minus,checkRep_iff,apply_iff,failAt]
  | case4 op a b ih =>
    have left := @ih a (by simp_wf; omega)
    have right := @ih b (by simp_wf; omega)
    rw [plan_binary, binary_run,EvaluatesIn]
    simp only [plan_hint]
    rw [bind_result]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [bind_result]
    refine exists_congr fun x => and_congr left ?_
    unfold calculate
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    split
    · simp only [pure,Except.pure,Except.ok.injEq]
    simp only [pure_bind]
    split
    · simp only [pure,Except.pure,Except.ok.injEq]
    rw [bind_result]
    refine exists_congr fun y => and_congr right ?_
    exact apply_iff r
  | case5 op args ih =>
    rw [plan, EvaluatesIn, hint]
    simp only [call, child, plan_hint]
    cases books.conversion? op
    case some c =>
      by_cases one : args.size = 1
      · let i : Fin args.size := ⟨0, by omega⟩
        have value (target : Option Integer) (z : Int) := @ih i target z
        dsimp only [i] at value
        simp only [one, ↓reduceDIte]
        cases h : c.widthless? (hint books (callOperand op (args[0]'(by omega)))) <;>
          simp [one, h, bind_result, value, converted_iff, failAt]
      · simp [one, failAt]
    simp only [value_run,Frame.StaticWord.applyInputs,child,plan_hint]
    rw [bind_result]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    have input (i : Fin args.size) (z : Int) :
        argumentLimit path op i args[i.val] r ((plan books path (callOperand op args[i.val])).run (callContext op r i)) = .ok z ↔
          EvaluatesIn books path (callContext op r i) (callOperand op args[i.val]) z ∧ InputFits op i r z :=
      argumentLimit_iff.trans (and_congr_left fun _ => ih i)
    simp only [applyCall,Bool.and_eq_true,beq_iff_eq]
    split
    · exact Mask.value_iff input
    split
    · rw [bind_result]
      exact exists_congr fun _ => and_congr (input ⟨0,by omega⟩ _) byteMember_iff
    · exact applied_iff input
  | case6 owner key part hit ih =>
    rw [plan,EvaluatesIn,hit]
    simp only [Frame.StaticWord.project,plan_hint,value_run]
    cases window : ((Frame.StaticWord.floating? owner).map Prod.fst <|> (hint books owner).stored?).bind
        (Frame.encodingWindow? part) with
    | none => simp [window,failAt]
    | some pair =>
      obtain ⟨offset,width⟩ := pair
      simp only [window]
      cases Frame.StaticWord.floating? owner <;> simp [bind_result,ih,and_assoc,pure,Except.pure]
  | case7 owner key miss =>
    rw [plan,EvaluatesIn,noPart miss,←property_iff]
    cases hit : Frame.StaticWord.property owner key with
    | error => simp [hit,failAt]
    | ok n => by_cases same : n = v <;> simp [hit,checkRep_iff,same]
  | case8 e a b c d f g =>
    rw [Frame.StaticWord.plan.eq_7 _ _ _ a b c d f g,EvaluatesIn.eq_7 _ _ _ _ _ a b c d f g]
    simp [failAt]

def Evaluates (books : Frame.StaticWord.Scope) (path : String) (e : Expr) (v : Int) :=
  EvaluatesIn books path none e v ∧ FitsRep (hint books e).rep v

theorem eval_iff : eval path e.site (plan books path e) = .ok v ↔ Evaluates books path e v := by
  simp [eval,bind_result,checkRep_iff,evalIn_iff,Evaluates,plan_hint]

theorem Evaluates.fits (h : Evaluates books path e v) : FitsRep (hint books e).rep v := h.2

open Total (Result)

private theorem checkRepResult (path site rep n) : Result path (checkRep path site rep n) := by
  unfold checkRep
  repeat' first | exact Result.syntaxError _ _ | trivial | split

private theorem checkResult (r : Integer) (path site n) : Result path (r.check path site n) := by
  unfold Integer.check
  split <;> first | exact Result.syntaxError _ _ | trivial

private theorem outputResult (r : Integer) (limit path op n) : Result path (r.result limit path op n) := by
  unfold Integer.result
  repeat' first | exact checkResult .. | exact Result.syntaxError _ _ | split

private theorem binaryResult (r : Integer) (kind path op x y) : Result path (r.apply kind path op x y) := by
  unfold Integer.apply
  by_cases bad : Frame.extremum op.text && !(r.domain.contains x && r.domain.contains y)
  · rw [if_pos bad]
    exact (Result.syntaxError _ _).bind (by intros; contradiction)
  rw [if_neg bad,pure_bind]
  repeat' first | exact outputResult .. | exact Result.syntaxError _ _ | trivial | split

private theorem resolveResult (h : Frame.StaticWord.Hint) (path op ctx) : Result path (h.resolve path op ctx) := by
  simp only [Frame.StaticWord.Hint.resolve]
  repeat' first | trivial | exact Result.syntaxError _ _ | split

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

private theorem callResult {args : Array Expr} {read : Fin args.size → Except String Int}
    (input : ∀ i, Result path (read i)) : Result path (applyCall books path op args read) := by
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

theorem evalInResult (books path ctx e) : Result path ((plan books path e).run ctx) := by
  induction e using Frame.StaticWord.plan.induct generalizing ctx with
  | case1 => rw [plan]; exact checkRepResult ..
  | case2 => rw [plan]; trivial
  | case3 _ _ arg =>
    rw [plan]
    simp only [unary]
    apply (resolveResult ..).bind
    intro r _
    apply (arg _).bind
    intro n _
    dsimp only
    repeat' first | rw [pure_bind] | exact outputResult .. | exact binaryResult .. | exact checkRepResult .. |
      exact Result.syntaxError _ _ | trivial | split
  | case4 op a b ih =>
    have left := @ih a (by simp_wf; omega)
    have right := @ih b (by simp_wf; omega)
    rw [plan_binary, binary_run]
    dsimp only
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
    exact binaryResult ..
  | case5 op args ih =>
    rw [plan]
    simp only [call, child]
    cases books.conversion? op
    case some c =>
      simp only
      split
      · simp only [value_run]
        split
        · exact Result.syntaxError _ _
        · apply (ih ⟨0, by omega⟩ _).bind
          intro _ _
          unfold Frame.StaticWord.Conversion.apply
          split <;> first | exact outputResult .. | exact checkResult ..
      · exact Result.syntaxError _ _
    simp only [value_run,Frame.StaticWord.applyInputs,child]
    apply (resolveResult ..).bind
    intro r _
    have input (i : Fin args.size) :
        Result path (argumentLimit path op i args[i.val] r ((plan books path (callOperand op args[i.val])).run (callContext op r i))) := by
      unfold argumentLimit
      split
      · exact (ih i _).bind fun _ _ => checkResult ..
      · exact ih i _
    exact callResult input
  | case6 owner key part hit ih =>
    rw [plan,hit]
    simp only [Frame.StaticWord.project]
    split
    · split
      · rw [pure_bind]; trivial
      · exact (ih _).bind (by intros; trivial)
    · exact Result.syntaxError _ _
  | case7 owner key miss =>
    rw [plan,noPart miss]
    dsimp only
    split <;> first | exact checkRepResult .. | exact Result.syntaxError _ _
  | case8 e a b c d f g =>
    rw [Frame.StaticWord.plan.eq_7 _ _ _ a b c d f g]
    exact Result.syntaxError _ _

theorem evalResult (books path e) : Result path (eval path e.site (plan books path e)) :=
  (evalInResult books path none e).bind fun _ _ => checkRepResult ..

end ViveProofs.Parser.Layout.Static
