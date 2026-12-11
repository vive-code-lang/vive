-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.Selection
import ViveProofs.Parser.Family.Fragment.Children

/-! A selected row keeps the physical line of its template. Local constants
    and static table columns cannot introduce line breaks into its operands. -/
namespace ViveProofs.Parser.Family.Lines
open Vive.Surface.Frame (rowTemplate)
open Vive.Surface.Frame.FamilyAssembly (Pick)
open Vive.Surface.Frame.FamilyDirective (Action bound selectionTokens)
open Vive.Surface.Frame.DeclarationFamily (Use)

private theorem bounded (s : Scanned path line n ts) (h : Environment env) (start : Nat) :
    Stream {path,tokens := bound env (rowTemplate ts) start} := by
  apply Projection.whole
  rw [bound,Array.toList_mapIdx]
  intro x mem
  obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp mem
  have clean := Projection.rejoined (scanned_iff.mpr s) _ (List.getElem_mem hi)
  split
  · exact clean
  · dsimp only
    split
    · exact Projection.substituted_text clean h
    · rw [Std.HashMap.getD_eq_getD_getElem?]
      cases hit : env[(rowTemplate ts).toList[i].text]? with
      | none => exact clean
      | some v => exact h _ _ hit

private theorem supplied {nm : String} (s : Staged.Supply src env nm codes) (h : Projection.Available src) : Projection.Books codes := by
  unfold Staged.Supply at s
  split at s
  · exact h _ s
  · rw [s]
    exact Projection.init

private theorem selector (s : Scanned path line n ts) (h : Environment env) (start : Nat) :
    Stream {path,tokens := selectionTokens env (rowTemplate ts) start} := by
  unfold selectionTokens
  split
  · exact Projection.whole (Projection.rejoined (scanned_iff.mpr s))
  · exact bounded s h start

def DirectiveValues : Action → Prop
  | .binding _ v => Single v
  | .rows f _ => ∀ vs ∈ f.rows.toList, Written vs.toList

private theorem conditional (b : Bool) (test : Option Bool) :
    DirectiveValues (.rows (Vive.Surface.Frame.FamilyDirective.whenEnabled b) test) := by
  cases b <;> simp [DirectiveValues,Vive.Surface.Frame.FamilyDirective.whenEnabled,Written]

theorem directiveValues (read : Staged.Request path line n env books previous d) (h : Environment env) (available : Projection.Available books) : DirectiveValues d := by
  obtain ⟨_,scan,start⟩ := read
  unfold Staged.Starts at start
  split at start
  · obtain ⟨_,_,_,_,_,_,⟨_,v,_,_,assigned⟩,rfl⟩ := start
    cases assigned with
    | word _ value =>
      cases v with
      | ofNat x => exact number x
      | negSucc x => exact (by decide : Single "-").append (number (x+1))
    | name _ tag loaded scope lookup =>
      exact (available _ loaded _ _ scope).names _ (Layout.Static.namedMember _ tag.fits lookup)
  · obtain ⟨v,_,rfl⟩ := start
    exact conditional _ _
  · obtain ⟨_,b,_,rfl⟩ := start
    exact conditional _ _
  · obtain ⟨_,_,_,_,_,_,ready,⟨_,spec,_,_⟩,rfl⟩ := start
    exact Projection.named_header spec (supplied ready available) (selector scan h _)
  · contradiction

private def Ready {u : Use} (rows : Except String (List (Pick u))) :=
  ∀ ps, rows = .ok ps → ∀ p ∈ ps, Environment p.env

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

private theorem chosen (u : Use) (available : Projection.Available u.books) (env : Vive.Surface.Frame.Substitution.Bindings) (i stop indent : Nat)
    (previous : Option Bool) (keep : Vive.Surface.Frame.FamilyAssembly.Margin) : Environment env → Ready (Staged.sequence u env i stop indent previous keep) := by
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
    cases hit : Vive.Surface.Frame.FamilyAssembly.request (Vive.Surface.Frame.FamilyAssembly.opens u.family.body i keep) u env i previous with
    | error msg => intro ps eq; cases eq
    | ok d =>
      have good : DirectiveValues d := by
        unfold Vive.Surface.Frame.FamilyAssembly.request at hit
        split at hit
        · cases hit; exact conditional _ _
        · exact directiveValues (Staged.read_iff.mp hit) valid available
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
          exact ih2 f row (selectedColumns _ (good row mem) valid)

theorem provided (copy : Fragment.Provided u pad out) (template_ : Written u.family.body.toList)
    (bindings : Environment u.bindings) (available : Projection.Available u.books) (padding_ : Single pad) : OutputRows out := by
  unfold Fragment.Provided at copy
  split at copy
  · obtain ⟨picks,selected,lines⟩ := copy
    intro r mem
    obtain ⟨_,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨p,hit,emits⟩ := lines.member at_
    have valid := chosen u available _ _ _ _ none {} bindings _ selected p (List.mem_of_getElem? hit)
    simp only [Staged.Emits] at emits
    split at emits
    · exact substitutedLiteral emits (template_.at_ _) padding_ valid
    · exact substituted emits (template_.at_ _) padding_ valid.scoped_
  · exact instance_ copy template_ bindings padding_

theorem leafRows (emits : Staged.Output (Vive.Surface.Frame.FamilyAssembly.leafUse path lines i stop codes first indent env) "" out)
    (input : Written lines.toList) (scope : Environment env) (books : Projection.Books codes) : OutputRows out := by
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
