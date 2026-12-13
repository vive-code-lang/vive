-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.Parser.Layout.Indent
import ViveProofs.Parser.Layout.Resolution
import ViveProofs.Parser.Layout.Emission.Sites

/-! A physical row is selected by its maximal line extent. Its
    optional code expansion preserves the column used for the
    indentation decision. The local statement expansion retains
    its header's site on the delimiter it contributes. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Grammar.Layout (indent)
open Vive.Surface.Frame.Logical (placeInlineCall)
open Vive.Surface.Frame.Logical.Layout
theorem bind_result (m : Except String α) (f : α → Except String β) :
    (m >>= f) = .ok y ↔ ∃ x, m = .ok x ∧ f x = .ok y :=
  except_bind_ok_iff

/-- A block header has a strictly deeper following row. -/
def Deeper (ts : Array Token) (pos stop : Nat) :=
  stop+1 < ts.size ∧ ts[pos]!.column < ts[stop]!.column

instance : Decidable (Deeper ts pos stop) := by unfold Deeper; infer_instance

theorem render_iff (raw : Line ts i j) (live : i+1 < ts.size) :
    render path ts codes i j hit kind = .ok e ↔
      ∃ line, Resolved codes path hit (ts.extract i j) line ∧
        emit path (placeInlineCall line kind) (decide (Deeper ts i j)) kind = .ok e ∧ (e.ending.opens → Deeper ts i j) := by
  unfold render
  dsimp only
  rw [bind_result]
  simp only [resolved_iff]
  apply exists_congr
  intro line
  apply and_congr_right
  intro resolved
  obtain ⟨_,eq⟩ := resolved.origin raw live
  have first := congrArg Site.column eq
  rw [first]
  simp only [Deeper, Bool.decide_and]
  cases emit path (placeInlineCall line kind) (decide (j+1 < ts.size) && decide (ts[i]!.column < ts[j]!.column)) kind with
  | error _ => simp [bind,Except.bind]
  | ok value =>
    rcases value with ⟨tokens,ending⟩
    rw [← Bool.decide_and]
    cases ending <;> by_cases h : j+1 < ts.size ∧ ts[i]!.column < ts[j]!.column <;>
      simp [Ending.opens,bind,Except.bind,pure,Except.pure,failAt,h] <;> rintro rfl <;> simp [Ending.opens]

/-- The output of the local expansion including the delimiter. -/
def spelling (e : Emission) :=
  match e.ending with
  | .complete => e.tokens.toList
  | .semi site => e.tokens.toList ++ [semi site]
  | .block head => e.tokens.toList ++ [indent head]
  | .binding head => indent head :: e.tokens.toList ++ [semi head.toSite]

theorem writes (e : Emission) (out : Array Token) :
    (e.write out).toList = out.toList ++ spelling e := by
  cases e with
  | mk ts ending => cases ending <;> simp [Emission.write,spelling,semi,indent,List.append_assoc]

/-- The selected child writes exactly as it would on a row of its own. -/
theorem Emission.Enclosed.writes (b : Emission.Enclosed line pos child e) :
    spelling e = Emission.inlineHead line pos ++ [indent line[0]!] ++
      spelling child ++ [line[0]!.toSite.token "<dedent>"] := by
  obtain ⟨done,tail,last,tokens⟩ := b
  cases h : child.ending <;> simp only [h,Emission.Closed] at last
  all_goals simp only [spelling,done,h,indent,semi,tokens,last,List.append_assoc,List.append_nil]

structure Printed (path : String) (ts : Array Token) (codes : Frame.Codes) (kind : RowKind)
    (i j : Nat) (e : Emission) : Prop where
  extent : Line ts i j
  expanded : ∃ hit line, (hit = true ↔ Qualified ts i j) ∧
    Resolved codes path hit (ts.extract i j) line ∧ Emission.Emitted (placeInlineCall line kind) (decide (Deeper ts i j)) kind e
  child : e.ending.opens → Deeper ts i j

theorem print_iff (live : i+1 < ts.size) :
    (let row := scan ts ts[i]!.line true i false
     row.1 = j ∧ render path ts codes i j row.2 kind = .ok e) ↔ Printed path ts codes kind i j e := by
  cases eq : scan ts ts[i]!.line true i false with
  | mk k hit =>
    dsimp only
    obtain ⟨extent,flag⟩ := (scan_iff (by omega)).mp eq
    simp only [Bool.false_eq_true,false_or,true_and] at flag
    constructor
    · rintro ⟨rfl,h⟩
      obtain ⟨line,h,res,child⟩ := (render_iff extent live).mp h
      exact ⟨extent,⟨hit,line,flag,h,Emission.emit_iff.mp res⟩,child⟩
    · rintro ⟨extent',⟨hit',line,flag',h,res⟩,child⟩
      have idx := extent.unique extent'
      subst k
      have both := flag.trans flag'.symm
      have same : hit' = hit := by cases hit <;> cases hit' <;> simp_all
      subst hit'
      exact ⟨rfl,(render_iff extent live).mpr ⟨line,h,Emission.emit_iff.mpr res,child⟩⟩

end ViveProofs.Parser.Layout
