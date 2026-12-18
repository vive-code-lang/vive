-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Step
import ViveProofs.Parser.Terminal

/-! A braced name interpolation is an eligible target or argument
    head. If its opening brace belongs to an operand, that whole
    hole remains within the same operand up to substitution. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls

theorem starts (h : Template.Hole ts i) : Symbol ts i ∧ Atom ts i :=
  ⟨.inr h,.inl (.inr h)⟩

theorem links (h : Template.Hole ts i) (types : Option (Nat × Nat) := none) :
    selector ts types (i+1) ∧ selector ts types (i+2) ∧ attached ts (i+1) ∧ attached ts (i+2) := by
  let punctuation := ["?","->",";",":=","=","{","}","("]
  have bad : ∀ n ∈ punctuation, ¬Frame.Template.holeName n = true := by decide +kernel
  have name : ts[i+1]!.text ∉ punctuation := fun hn => bad _ hn h.named
  simp only [punctuation,List.mem_cons,List.not_mem_nil,or_false,not_or] at name
  have one : adjacent ts (i+1) := by simp [adjacent,h.a.column]
  have two : adjacent ts (i+2) := by simp [adjacent,h.b.column]
  have known := Template.hole_iff.mpr h
  simp [selector,attached,one,two,name,h.right,known]

private theorem keeps (r : Run limit p start_ stop_) (open_ : k < stop_) (fits : k+2 < limit)
    (a : p (k+1)) (b : p (k+2)) : k+3 ≤ stop_ := by
  rcases r.stop with full | no
  · omega
  · have left : stop_ ≠ k+1 := by intro eq; rw [eq,a] at no; cases no
    have right : stop_ ≠ k+2 := by intro eq; rw [eq,b] at no; cases no
    omega

theorem Run.callee_hole (r : Run limit (selector ts types) start_ stop_) (h : Template.Hole ts k)
    (opened : k < stop_) (fits : k+2 < limit) : k+3 ≤ stop_ :=
  keeps r opened fits (links h types).1 (links h types).2.1

theorem Run.argument_hole (r : Run limit (attachedOperand ts call i) start_ stop_) (h : Template.Hole ts k)
    (opened : k < stop_) (fits : k+2 < limit) : k+3 ≤ stop_ :=
  keeps r opened fits (by simp [attachedOperand,(links h).2.2.1]) (by simp [attachedOperand,(links h).2.2.2])

theorem Args.hole (args : Args ts limit call comma i stop_ xs) (h : Template.Hole ts k)
    (first : i ≤ k) (opened : k < stop_) (fits : k+2 < limit) :
    ∃ a b, i ≤ a ∧ a ≤ k ∧ k+3 ≤ b ∧ b ≤ stop_ ∧ Atom ts a ∧ Run limit (attachedOperand ts call a) (a+1) b := by
  induction args with
  | last | boundary => omega
  | @more i j stop_ _ _ _ _ ok r tail ih =>
    by_cases here : k < j
    · exact ⟨i,j,Nat.le_refl _,first,r.argument_hole h here fits,tail.bounds.1,ok,r⟩
    · obtain ⟨a,b,lo,rest⟩ := ih (by omega) opened
      have next_ := r.start
      exact ⟨a,b,by omega,rest⟩

theorem ListHead.fitsHole (head : ListHead ts i limit g) (h : Template.Hole ts k)
    (opened : k < g.limit) (fits : k+2 < limit) : k+2 < g.limit := by
  cases head with
  | call => exact fits
  | names n =>
    have one : namePart ts (k+1) := by
      have key := h.named
      unfold Frame.Template.holeName at key
      split at key
      · rename_i quoted
        unfold Vive.Source.memberName at key
        split at key
        · simp [namePart,symbol,Frame.Template.namePart,Frame.placeWord,Frame.quotedName,quoted,key]
        · have first : ts[k+1]!.text.get 0 = '`' := beq_iff_eq.mp quoted
          simp +decide [Vive.Identifier.valid,Vive.Identifier.prefixEnd?,first] at key
      · simp [namePart,symbol,Frame.Template.namePart,Frame.placeWord,Frame.placeName,key]
    have two : namePart ts (k+2) := by simp [namePart,h.right,Template.hole_iff.mpr h]
    exact keeps n.names opened fits one two

/-- The physical line, assignment marker and terminal marker supply
    the fit condition for every accepted interpolation. -/
theorem Step.operand (s : Step ts i j (some ins)) (end_ : EndMarker ts) (h : Template.Hole ts k)
    (first : ins.first ≤ k) (opened : k < ins.stop) :
    ∃ a b, ins.first ≤ a ∧ a ≤ k ∧ k+3 ≤ b ∧ b ≤ ins.stop ∧ Atom ts a ∧ Run ins.limit (attachedOperand ts ins.call a) (a+1) b := by
  have found := s.valid
  cases s with
  | call _ extent _ =>
    have lo := found.bounds.1
    have hi := found.bounds.2.2
    have here : k < j := by omega
    have valid := end_.before (i:=k+2) h.b.next (by simp [h.right])
    have fits {n} (row : Line ts i n) (hi : k < n) : k+2 < n := by
      have one := row.follows (by omega) hi (by omega) h.a.line
      exact row.follows (by omega) one (by omega) h.b.line
    have stop_ : k+2 < j := by
      cases extent with
      | ordinary row _ => exact fits row here
      | tested row _ run =>
        have x : beforeTransfer ts (k+1) := by simp [beforeTransfer,(links h).2.2.1]
        have y : beforeTransfer ts (k+2) := by simp [beforeTransfer,(links h).2.2.2]
        exact keeps run here (fits row (Nat.lt_of_lt_of_le here run.bound)) x y
    exact found.args.hole h first opened
      (found.first.fitsHole h (Nat.lt_of_lt_of_le opened found.args.bounds.2) stop_)

end ViveProofs.Parser.Layout.Calls
