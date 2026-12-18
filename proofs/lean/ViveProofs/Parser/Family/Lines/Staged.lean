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
    case literal signed promoted => cases promoted <;> cases signed <;> decide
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

theorem initializerSingle (value : Layout.Static.Initializer {codes := books} path tokens site text)
    (_available : Projection.Available books) (written : ∀ t ∈ tokens, Single t.text) : Single text := by
  unfold Layout.Static.Initializer at value
  split at value
  · rename_i literal
    simp only [Bool.and_eq_true,beq_iff_eq] at literal
    have live : 0 < tokens.size := by rw [literal.1]; decide
    rw [value.1,getElem!_pos tokens 0 live]
    exact written _ (Array.getElem_mem live)
  obtain ⟨v,_,_,rfl⟩ := value
  exact constant _

theorem directiveValues (read : Staged.Request path line n env books previous d sources) (h : Environment env) (available : Projection.Available books) : DirectiveValues d := by
  obtain ⟨ts,scan,start⟩ := read
  unfold Staged.Starts at start
  split at start
  · obtain ⟨_,t,text,_,value,rfl⟩ := start
    change Single text
    exact initializerSingle value available (fun _ mem => Projection.operand scan h mem)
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
        apply join (a := .ok [_])
        · intro ps eq; cases eq
          exact List.forall_mem_cons.mpr ⟨valid,by simp⟩
        apply ih1 key value
        exact many (xs := [(key,value)]) valid (List.forall_mem_cons.mpr ⟨good,by simp⟩)
      | rows f test =>
        simp only [bind,Except.bind]
        split
        · intro ps eq; cases eq
        · apply join (a := .ok _) ?_ ?_
          · intro ps eq; cases eq
            simp [valid]
          apply join _ (ih3 test valid)
          apply copies
          intro row mem
          rw [Array.toList_zipIdx] at mem
          apply ih2 f row
          rw [Composed.row_values]
          exact selectedColumns _ (good row.1 (List.fst_mem_of_mem_zipIdx mem)) valid

open Vive.Surface.Frame.DeclarationFamily (Use RowBindings blockRows bindingRows)

private theorem blockRows_all {enter : α → List String → α} (ok : α → Prop) (initial : ok fixed)
    (open_ : ∀ env, ok env → ∀ ks, ok (enter env ks)) :
    ∀ env ∈ blockRows plan fixed enter, ok env := by
  let valid (s : List (Nat × α) × Array α) := (∀ x ∈ s.1, ok x.2) ∧ ∀ x ∈ s.2, ok x
  have all : valid (plan.foldl (blockRows.push fixed enter) ([],Array.emptyWithCapacity plan.size)) := by
    rw [←Array.foldl_toList]
    apply List.foldlRecOn (motive := valid)
    · simp [valid]
    rintro ⟨stack,rows⟩ ⟨bound,written⟩ ⟨stop,keys⟩ _
    let live := stack.dropWhile (·.1 <= rows.size)
    have still : ∀ slot ∈ live, ok slot.2 := fun slot h => bound slot ((List.dropWhile_sublist _).subset h)
    let parent := (live.head?.map Prod.snd).getD fixed
    have allowed : ok parent := by
      unfold parent
      cases h : live.head? with
      | none => exact initial
      | some slot => exact still slot (List.mem_of_mem_head? h)
    have append : ∀ a, ok a → ∀ x ∈ rows.push a, ok x := by
      intro a h x mem
      rcases Array.mem_push.mp mem with before | rfl
      · exact written _ before
      · exact h
    unfold blockRows.push
    dsimp only
    split
    · exact ⟨still,append parent allowed⟩
    have inner := open_ parent allowed keys
    exact ⟨List.forall_mem_cons.mpr ⟨inner,still⟩,append _ inner⟩
  exact all.2

private theorem Environment.row {env : RowBindings} (h : Environment env.1) :
    ∀ line ∈ bindingRows scopes env, Environment line.1 := by
  unfold bindingRows
  let valid := fun row : RowBindings => Environment row.1
  apply blockRows_all valid
  · rw [← Array.foldl_toList]
    apply List.foldlRecOn (motive := valid) _ _ h
    rintro ⟨bs,ks⟩ good key _ name v hit
    dsimp only at hit
    rw [Std.HashMap.getElem?_erase] at hit
    split at hit
    · contradiction
    · exact good _ _ hit
  intro outer good names
  apply List.foldlRecOn (motive := valid) _ _ good
  rintro ⟨bs,ks⟩ prev key _
  cases hit : env.1[key]? with
  | some v => exact Environment.insert prev key (h _ _ hit)
  | none => exact prev

theorem Environment.atLine {u : Use} (h : Environment u.bindings) (i : Nat) :
    Environment (u.atLine i).bindings := by
  change Environment (u.rows[i]?.getD (u.bindings,u.keys)).1
  cases hit : u.rows[i]? with
  | none => exact h
  | some row =>
    have mem := Array.mem_of_getElem? hit
    unfold Use.rows at mem
    cases scopes : u.family.locals.scopes? <;> simp only [scopes,Option.elim] at mem
    · simp at mem
    · exact Environment.row (env := (u.bindings,u.keys)) h row mem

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
    · cases emits; exact (by decide : Single "")
    split at emits
    · exact substitutedLiteral emits (template_.at_ _) padding_ valid
    · exact substituted emits (template_.at_ _) padding_ valid.scoped_
  · intro r mem
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,src⟩ := copy.member hit
    exact substituted src (template_.at_ _) padding_ (bindings.atLine _).scoped_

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
