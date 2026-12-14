-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Assembly
import ViveProofs.Parser.Family.Directive.Request

/-! The specification concatenates complete intervals. A binding selects
    its remaining siblings, and each copy sees the same surrounding scope.
    The implementation appends to one buffer across nested selections. -/
namespace ViveProofs.Parser.Family.Staged
open Vive.Surface
open Vive.Surface.Frame
open Vive.Surface.Frame.FamilyAssembly
open DeclarationFamily (Use)

private abbrev Rows (α : Type) := Except String (List α)

private def before (pre : List α) (rows : Rows α) := rows.map (pre ++ ·)

private def cat (first last : Rows α) := first.bind fun xs => before xs last

def copies (emit : α → Rows β) : List α → Rows β
  | [] => .ok []
  | x::xs => cat (emit x) (copies emit xs)

private theorem join (pre : List β) (a b : Rows β)
    (partial_ : Except String (Array β)) (step : Array β → Except String (Array β))
    (first : partial_.map Array.toList = before pre a)
    (next : ∀ out, (step out).map Array.toList = before out.toList b) :
    (partial_.bind step).map Array.toList = before pre (cat a b) := by
  cases partial_ <;> cases a <;> simp [Except.map,before] at first
  · simp [Except.bind,Except.map,before,cat,first]
  · simp only [Except.bind,next,first]
    cases b <;> simp [before,cat,Except.bind,Except.map]

private theorem gather (f : Array β → α → Except String (Array β)) (g : α → Rows β)
    (step : ∀ out r, (f out r).map Array.toList = before out.toList (g r))
    (xs : List α) (init : Array β) :
    (xs.foldlM f init).map Array.toList = before init.toList (copies g xs) := by
  induction xs generalizing init with
  | nil => simp [copies,Except.map,before,pure,Except.pure]
  | cons x xs ih => exact join _ _ _ _ _ (step init x) ih

def sequence (u : Use) (bindings : FamilyOutput.InstanceScope) (i stop indent : Nat) (previous : Option Bool := none) (keep : Margin := {}) : Except String (List (Pick u)) := do
  if live : i < stop ∧ i < u.family.body.size then
    let family := u.family
    let line := family.body[i]!
    let number := family.firstLine+i
    let pad := FamilyBody.padding line
    let p : Pick u := ⟨⟨i,live.2⟩,min (indent-keep.width) pad,bindings,Nat.min_le_right ..⟩
    let block := opens family i keep
    let staged := !family.literal.val.operands.contains i && directive (AssemblyHead.read line) indent keep
    if !block && !staged then
      before [p] (sequence u bindings (i+1) stop indent none keep)
    else if !block && pad != indent then
      failAt family.file (Site.atPosition number (pad+1)) "S_SYNTAX" "inconsistent assembly selection indentation"
    else
      match ← FamilyAssembly.request block u bindings i previous with
      | .binding key value =>
        sequence u (bindings.insert key value) (resume family i) stop indent none keep
      | .rows selection test =>
        let first := FamilyBody.next family.body FamilyBody.content (resume family i)
        let width := FamilyBody.padding (family.body[first]?.getD "")
        if first >= stop || width <= pad then
          failAt family.file (Site.atPosition number (pad+1)) "S_SYNTAX" "expected an indented static body"
        let limit := (boundary family pad first).val
        let part := copies (fun row =>
          sequence u ((bindings.plan selection family.body).select row.1 row.2) (if block then i+1 else first) limit width none (if block then keep.enter line (width-indent) else keep)) selection.rows.zipIdx.toList
        before (if block then [p] else []) (cat part (sequence u bindings limit stop indent test keep))
  else return []
termination_by u.family.body.size - i
decreasing_by
  all_goals try omega
  all_goals
    have progress := resume_gt u.family live.2
    try omega
  all_goals
    have earlier := FamilyBody.next_ge family.body FamilyBody.content (resume family i)
    have later := (boundary family pad first).property
    dsimp only [pad,line,first,family] at earlier later
    first | omega | split <;> omega

private theorem prependNone (out : Array β) (r : Rows β) :
    before out.toList r = before out.toList (before [] r) := by
  cases r <;> rfl

private theorem prependOne (out : Array β) (x : β) (r : Rows β) :
    before (out.push x).toList r = before out.toList (before [x] r) := by
  cases r <;> simp [before,Except.map]

private theorem padding (line : String) : (AssemblyHead.read line).padding = FamilyBody.padding line := rfl

theorem order (u : Use) (bindings : FamilyOutput.InstanceScope) (i stop indent : Nat) (out : Array (Pick u)) (previous : Option Bool) (keep : Margin) :
    (plan u bindings i stop indent out previous keep).map Array.toList = before out.toList (sequence u bindings i stop indent previous keep) := by
  fun_induction plan
  all_goals rw [plan,sequence]
  all_goals simp_all +zetaDelta only [DeclarationFamily.head,padding,dite_true,dite_false,ite_true,ite_false,true_and,Bool.false_eq_true]
  case case1 => exact prependOne ..
  case case2 => rfl
  case case4 => simp [before,Except.map,pure,Except.pure]
  case case3 env i stop indent out previous keep live family line pad block staged guard same ih1 ih2 ih3 =>
    cases hit : FamilyAssembly.request (opens u.family i keep) u env i previous with
    | error msg => rfl
    | ok d =>
      cases d with
      | binding key value => exact ih1 key value
      | rows f test =>
        simp only [bind,Except.bind,if_neg guard,if_neg same]
        split
        · rfl
        · let selected := env.plan f u.family.body
          have each (acc : Array (Pick u)) (row : Array String × Nat) := ih2 acc (selected.select row.1 row.2)
          rw [Array.toList_zipIdx]
          refine (join _ _ _ _ _ (gather _ _ each f.rows.toList.zipIdx _) (ih3 test)).trans ?_
          split
          · exact prependOne ..
          · exact prependNone ..

/-- An open block runs once with the caller's bindings and the same
    number of leading spaces removed as on the opener. -/
theorem opened (keep : Margin) (line : String) (h : indent ≤ width)
    (open_ : request true u env i prev = .ok (.rows f test)) :
    f.rows.zipIdx.toList.map (fun row =>
      let inner := (env.plan f u.family.body).select row.1 row.2
      (inner.values,inner.keys)) = [(env.values,env.keys)] ∧
    width - (keep.enter line (width-indent)).width = indent - keep.width := by
  cases open_
  constructor
  · rcases env with ⟨values, keys, _ | ⟨owner, rows⟩⟩ <;> rfl
  · simp only [Margin.enter]; omega

def selection (u : Use) := sequence u (FamilyAssembly.start u) 0 u.family.body.size u.family.indent

theorem schedule_eq : (schedule u).map Array.toList = selection u := by
  rw [schedule,order]
  change before [] (selection u) = selection u
  cases selection u <;> rfl

theorem projection (u : Use) (pad : String) :
    render u pad = (selection u).bind (List.mapM (Pick.line pad)) := by
  rw [render,←schedule_eq]
  cases schedule u <;> rfl

end ViveProofs.Parser.Family.Staged
