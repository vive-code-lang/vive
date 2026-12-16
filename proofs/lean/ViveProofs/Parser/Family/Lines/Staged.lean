-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.Selection
import ViveProofs.Parser.Family.Lines.Templates
import ViveProofs.Parser.Family.Fragment.Children
import ViveProofs.Parser.Family.Composed.Binding

/-! A selected row keeps the physical line of its template. Local constants
    and static table columns cannot introduce line breaks into its operands. -/
namespace ViveProofs.Parser.Family.Lines
open Vive.Surface.Frame (rowTemplate)
open Vive.Surface.Frame.FamilyAssembly (Pick)
open Vive.Surface.Frame.FamilyDirective (Action operands)
open Vive.Surface.Frame.DeclarationFamily (Use)

def DirectiveValues : Action → Prop
  | .binding _ v => Single v
  | .rows f _ => ∀ vs ∈ f.rows.toList, Written vs.toList

private theorem conditional (b : Bool) (test : Option Bool) :
    DirectiveValues (.rows (Vive.Surface.Frame.FamilyDirective.whenEnabled b) test) := by
  cases b <;> simp [DirectiveValues,Vive.Surface.Frame.FamilyDirective.whenEnabled,Written]

private theorem constant (v : Vive.Surface.Frame.StaticWord.Constant) : Single (v.spelling {codes := books}) := by
  unfold Vive.Surface.Frame.StaticWord.Constant.spelling
  split
  · cases v.number != 0 <;> decide
  · apply integerSpelling
    cases v.hint <;> simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    case fixed t =>
      have rep : Single t.domain.rep.spelling := by
        unfold Vive.Core.IntRep.spelling
        repeat' first | apply Single.append | exact number _ | decide | split
      have ty : Single t.domain.spelling := by
        unfold Vive.Core.IntDomain.spelling
        repeat' first | exact rep | apply Single.append | exact integer _ | decide | split
      split <;> simp [ty]
      decide
    all_goals simp

theorem directiveValues (read : Staged.Request path line n env books previous d sources) (h : Environment env) (available : Projection.Available books) : DirectiveValues d := by
  obtain ⟨ts,scan,start⟩ := read
  unfold Staged.Starts at start
  split at start
  · obtain ⟨_,t,text,_,value,rfl⟩ := start
    change Single text
    unfold Layout.Static.Initializer at value
    split at value
    · rename_i literal
      simp only [Bool.and_eq_true,beq_iff_eq] at literal
      have live : 0 < (operands sources env (rowTemplate ts) t.pos).size := by rw [literal.1]; decide
      rw [value.1,getElem!_pos (operands sources env (rowTemplate ts) t.pos) 0 live]
      exact Projection.operand scan h (Array.getElem_mem live)
    obtain ⟨v,_,assigned⟩ := value
    cases assigned with
    | word => exact constant _
    | name _ tag loaded scope lookup =>
      exact (((available _ loaded).atSite _).1 _ _ scope).names _ (Layout.Static.namedMember _ _ lookup)
  · obtain ⟨v,_,_,rfl⟩ := start
    exact conditional _ _
  · obtain ⟨_,b,_,rfl⟩ := start
    exact conditional _ _
  · obtain ⟨_,sel,rfl⟩ := start
    exact Projection.loopValues sel scan available h
  · contradiction

private def Ready {u : Use} (rows : Except String (List (Pick u))) :=
  ∀ ps, rows = .ok ps → ∀ p ∈ ps, Environment p.env.values

private theorem join {u : Use} {a b : Except String (List (Pick u))}
    (ha : Ready a) (hb : Ready b) : Ready (a.bind fun ps => b.map (ps ++ ·)) := by
  intro ps hit
  cases a <;> cases b <;> cases hit
  exact List.forall_mem_append.mpr ⟨ha _ rfl,hb _ rfl⟩

private theorem copies {u : Use} {f : α → Except String (List (Pick u))}
    (h : ∀ a ∈ xs, Ready (f a)) : Ready (Staged.copies f xs) := by
  induction xs with
  | nil => simp [Staged.copies,Ready]
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp h
    exact join first (ih rest)

private theorem chosen (u : Use) (available : Projection.Available u.books) (env : Vive.Surface.Frame.FamilyOutput.InstanceScope) (i stop indent : Nat)
    (previous : Option Bool) (keep : Vive.Surface.Frame.FamilyAssembly.Margin) : Environment env.values → Ready (Staged.sequence u env i stop indent previous keep) := by
  fun_induction Staged.sequence
  all_goals rw [Staged.sequence]
  all_goals simp_all +zetaDelta only [dite_true,dite_false,ite_true,ite_false,true_and,Bool.false_eq_true]
  case case1 ih =>
    intro valid
    apply join (a := .ok [_]) _ (ih valid)
    intro ps eq
    cases eq
    exact List.forall_mem_cons.mpr ⟨valid,by simp⟩
  case case4 => simp [Ready,pure,Except.pure]
  case case2 => intro _ ps eq; cases eq
  case case3 env i stop indent previous keep live family line pad block staged guard same ih1 ih2 ih3 =>
    intro valid
    cases hit : Vive.Surface.Frame.FamilyAssembly.request (Vive.Surface.Frame.FamilyAssembly.opens u.family i keep) u env i previous with
    | error msg => intro ps eq; cases eq
    | ok d =>
      have good : DirectiveValues d := by
        unfold Vive.Surface.Frame.FamilyAssembly.request at hit
        split at hit
        · cases hit; exact conditional _ _
        · rw [Vive.Surface.Frame.DeclarationFamily.selector_eq] at hit
          apply directiveValues (Staged.read_iff.mp hit) valid
          intro cs loaded
          change u.books.get.map env.codes = .ok cs at loaded
          cases found : u.books.get <;> rw [found] at loaded
          · cases loaded
          · cases loaded
            have original := available _ found
            exact original
      cases d with
      | binding key value =>
        apply ih1 key value
        exact many (xs := [(key,value)]) valid (List.forall_mem_cons.mpr ⟨good,by simp⟩)
      | rows f test =>
        simp only [bind,Except.bind]
        split
        · intro ps eq; cases eq
        · apply join (a := .ok _) ?_ ?_
          · intro ps eq; cases eq
            split <;> simp [valid]
          apply join _ (ih3 test valid)
          apply copies
          intro row mem
          rw [Array.toList_zipIdx] at mem
          apply ih2 f row
          rw [Composed.row_values]
          exact selectedColumns _ (good row.1 (List.fst_mem_of_mem_zipIdx mem)) valid

theorem Environment.visible (h : Environment env) (s : Vive.Surface.Frame.FragmentLocals) (i : Nat) :
    Environment (s.visible i env) := by
  unfold Vive.Surface.Frame.FragmentLocals.visible
  rw [←Array.foldl_toList]
  generalize s.spans.toList = xs
  induction xs generalizing env with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    obtain ⟨k,intervals⟩ := x
    dsimp only
    split
    · exact h
    split
    · exact h.erase k
    split
    · exact h
    cases hit : env["`" ++ k ++ "`"]? with
    | none => exact h
    | some v => exact h.insert _ (h _ _ hit)

theorem provided (copy : Fragment.Provided u pad out) (template_ : Written u.family.body.toList)
    (bindings : Environment u.bindings) (available : Projection.Available u.books) (padding_ : Single pad) : OutputRows out := by
  unfold Fragment.Provided at copy
  split at copy
  · obtain ⟨picks,selected,lines⟩ := copy
    intro r mem
    obtain ⟨_,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨p,hit,emits⟩ := lines.member at_
    have valid := chosen u available (Vive.Surface.Frame.FamilyAssembly.start u) _ _ _ none {} bindings _ selected p (List.mem_of_getElem? hit)
    simp only [Staged.Emits] at emits
    split at emits
    · exact substitutedLiteral emits (template_.at_ _) padding_ valid
    · exact substituted emits (template_.at_ _) padding_ valid.scoped_
  · intro r mem
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,src⟩ := copy.member hit
    exact substituted src (template_.at_ _) padding_ (bindings.visible _ _).scoped_

theorem leafRows (emits : Staged.Output (Vive.Surface.Frame.FamilyAssembly.leafUse path lines i stop codes first indent env) "" out)
    (input : Written lines.toList) (scope : Environment env.values) (books : Projection.Books codes) : OutputRows out := by
  let u := Vive.Surface.Frame.FamilyAssembly.leafUse path lines i stop codes first indent env
  apply provided (u := u) (pad := "") emits _ scope _ (by decide)
  · intro v mem
    change v ∈ (lines.extract i stop).toList at mem
    rw [Array.toList_extract] at mem
    exact input _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))
  · intro _ hit
    cases Except.ok.inj hit
    exact books

end ViveProofs.Parser.Family.Lines
