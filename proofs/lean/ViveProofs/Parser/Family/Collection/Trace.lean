-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Collection.Walk

/-! An entry splits the collection walk into the earlier declarations,
    its own publication, and the remaining file. Its saved policies
    come from that precise prefix. -/
namespace ViveProofs.Parser.Family

namespace Collection

private theorem single (h : Visit path lines mask s xs t) (mem : e ∈ xs) : xs = [e] := by
  cases h <;> simp_all

theorem Visit.published (h : Visit path lines mask s [e] t) :
    ¬mask (s.pos+1) ∧ Directive.Defines lines[s.pos]! ∧ Kind lines[s.pos]! e.statements ∧
    Publishes path lines e.statements s e ∧ t = e.insert path s := by
  cases h with
  | named visible _ tag kind pub => rw [pub.context]; exact ⟨visible,tag,kind,pub,rfl⟩

theorem Walk.cut (h : Walk path lines mask s xs t) (mem : e ∈ xs) :
    ∃ left right u v, xs = left ++ e::right ∧ Walk path lines mask s left u ∧ Visit path lines mask u [e] v ∧
      Walk path lines mask v right t := by
  induction h with
  | here => contradiction
  | @next _ before _ after_ _ live step rest ih =>
    rcases List.mem_append.mp mem with here | later
    · obtain rfl := single step here
      exact ⟨[],_,_,_,rfl,.here,step,rest⟩
    · obtain ⟨left,right,u,v,eq,first,one,last⟩ := ih later
      exact ⟨before++left,right,u,v,by rw [eq,List.append_assoc],.next live step first,one,last⟩

def Visible (path : String) (lines : Array String) (mask : Nat → Prop) (e : Entry) :=
  ¬mask (e.index+1) ∧ Directive.Defines lines[e.index]! ∧ Kind lines[e.index]! e.statements ∧ Definition path lines e

theorem Walk.visible (h : Walk path lines mask s xs t) (mem : e ∈ xs) : Visible path lines mask e := by
  obtain ⟨_,_,_,_,_,_,pub,_⟩ := h.cut mem
  obtain ⟨shown,tag,kind,one,_⟩ := pub.published
  unfold Visible; rw [one.index]
  exact ⟨shown,tag,kind,one.toDefinition⟩

theorem Walk.prefix_state (h : Walk path lines mask s xs t) (mem : e ∈ xs) :
    ∃ left u, Walk path lines mask s left u ∧ u.pos = e.index ∧
      (u.arithmetic = e.arithmetic ∧ u.roles = e.roles) ∧ u.families[e.name.text]? = none := by
  obtain ⟨_,_,_,_,_,prior,pub,_⟩ := h.cut mem
  obtain ⟨_,_,_,one,_⟩ := pub.published
  exact ⟨_,_,prior,one.index.symm,⟨one.mode.symm,one.roles.symm⟩,one.fresh⟩

private theorem Walk.recorded (h : Walk path lines mask s xs t) (hit : (line,raw) ∈ t.roles) :
    (line,raw) ∈ s.roles ∨ 0 < line ∧ line ≤ t.pos ∧ ¬mask line ∧ lines[line-1]? = some raw := by
  induction h with
  | here => exact .inl hit
  | @next s xs t ys u live step rest ih =>
    rcases ih hit with earlier | last
    · have fwd := rest.forward
      cases step with
      | hidden | selected | named => exact .inl earlier
      | other visible _ _ _ =>
        change (line,raw) ∈ s.record lines[s.pos]! at earlier
        unfold Vive.Surface.Frame.Collection.State.record at earlier
        have origins (take : Bool) (mem : (line,raw) ∈
            (if take then s.roles.push (s.pos+1,lines[s.pos]!) else s.roles)) :
            (line,raw) ∈ s.roles ∨ (line,raw) = (s.pos+1,lines[s.pos]!) := by
          split at mem
          · exact Array.mem_push.mp mem
          · exact .inl mem
        rcases origins _ earlier with prev | eq
        · exact .inl prev
        · cases eq
          exact .inr ⟨Nat.zero_lt_succ _,fwd,visible,by simp [live,getElem!_pos lines s.pos live]⟩
    · exact .inr last

/-- Each retained role directive has a visible authored line
    strictly before the definition's header. -/
theorem Walk.role_origin (h : Walk path lines mask {} xs t) (mem : e ∈ xs)
    (hit : (line,raw) ∈ (e.family path).roles) :
    0 < line ∧ line ≤ e.index ∧ ¬mask line ∧ lines[line-1]? = some raw := by
  obtain ⟨_,_,prior,index,⟨_,roles⟩,_⟩ := h.prefix_state mem
  change (line,raw) ∈ (if e.statements then #[] else e.roles) at hit
  split at hit
  · simp at hit
  rw [←roles] at hit
  rcases prior.recorded hit with empty | done
  · simp at empty
  · rwa [index] at done

theorem Walk.index (h : Walk path lines mask s xs t) (mem : e ∈ xs) : s.pos ≤ e.index := by
  obtain ⟨_,_,prior,eq,_⟩ := h.prefix_state mem
  rw [←eq]; exact prior.forward

def Ordered (xs : List Entry) := xs.Pairwise (fun a b => a.body.stop ≤ b.index)

theorem Walk.ordered (h : Walk path lines mask s xs t) : Ordered xs := by
  induction h with
  | here => exact .nil
  | next _ step rest ih =>
    cases step with
    | named => exact .cons (fun _ m => rest.index m) ih
    | hidden _ | selected _ _ _ | other _ _ _ _ => exact ih

end Collection

end ViveProofs.Parser.Family
