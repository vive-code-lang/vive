-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Order

/-! The shared constraint check factors into one condition per
    procedure. Among the worlds that type all the bodies,
    every procedure must have one permitted requirement list. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

def Regular (inputs : World → Prop) (env : TypeEnv) (binder : Option Ty) (ws : List Work) :=
  ∀ a ∈ ws, ∀ w v xs ys, inputs w → inputs v → Procedure env binder a w xs → Procedure env binder a v ys →
    xs.length = ys.length

theorem regular (h : Profile allowed q ws) : Regular (Alternatives q (world q)) q.env q.binder? ws.toList := by
  intro a mem w v xs ys hw hv x y
  have built := procedure h.start (h.rows a (Array.mem_toList.mp mem))
  have one : Solution q (RuleOf q.env q.binder? a) w () xs := ⟨hw,x⟩
  have two : Solution q (RuleOf q.env q.binder? a) v () ys := ⟨hv,y⟩
  obtain ⟨_,_,run⟩ := (possible built).mpr ⟨_,_,_,one⟩
  rw [run] at built
  obtain ⟨cs,r⟩ := built
  obtain ⟨_,_,_,left⟩ := (solutions r h.start.inputs.captures).mp one
  obtain ⟨_,_,_,right⟩ := (solutions r h.start.inputs.captures).mp two
  simp [←left,←right,demands]

def Agreement (env : TypeEnv) (spec : World → List Demand → Prop) (w v : World) :=
  ∀ xs ys, spec w xs → spec v ys → xs = ys ∧ ∀ d ∈ xs, Demand.permitted env d

theorem factors {inputs : World → Prop} (ws : List Work) (regular_ : Regular inputs env b ws)
    (hw : inputs w) (hv : inputs v) (left : ∃ ds, Joint env b w ws ds) (right : ∃ ds, Joint env b v ws ds) :
    Agreement env (Joint env b · ws) w v ↔ ∀ a ∈ ws, Agreement env (Procedure env b a) w v := by
  induction ws with
  | nil => simp [Agreement,empty]
  | cons a ws ih =>
    have split_ := regular_ a (.head _)
    have later : Regular inputs env b ws := fun j hit => regular_ j (.tail _ hit)
    obtain ⟨_,one⟩ := left
    obtain ⟨_,_,x,s,_⟩ := next.mp one
    obtain ⟨_,two⟩ := right
    obtain ⟨_,_,y,t,_⟩ := next.mp two
    rw [List.forall_mem_cons,←ih later ⟨_,s⟩ ⟨_,t⟩]
    constructor
    · intro ok
      constructor
      · intro xs ys p q
        obtain ⟨eq,uses⟩ := ok _ _ (.next p s) (.next q t)
        exact ⟨List.append_inj_left eq (split_ _ _ _ _ hw hv p q),(List.forall_mem_append.mp uses).1⟩
      · intro xs ys p q
        obtain ⟨eq,uses⟩ := ok _ _ (.next x p) (.next y q)
        exact ⟨List.append_inj_right eq (split_ _ _ _ _ hw hv x y),(List.forall_mem_append.mp uses).2⟩
    · rintro ⟨fst,snd⟩ _ _ p q
      obtain ⟨_,_,x,s,rfl⟩ := next.mp p
      obtain ⟨_,_,y,t,rfl⟩ := next.mp q
      obtain ⟨e,ok⟩ := fst _ _ x y
      obtain ⟨f,also⟩ := snd _ _ s t
      exact ⟨by rw [e,f],List.forall_mem_append.mpr ⟨ok,also⟩⟩

def Whole (inputs : World → Prop) (env : TypeEnv) (b : Option Ty) (ws : List Work) (w : World) :=
  inputs w ∧ ∀ a ∈ ws, ∃ ds, Procedure env b a w ds

theorem whole_iff : Whole inputs env b ws w ↔ inputs w ∧ ∃ ds, Joint env b w ws ds := by rw [Whole,all]

def Uniform (inputs : World → Prop) (env : TypeEnv) (b : Option Ty) (ws : List Work) :=
  ∃ w, Whole inputs env b ws w ∧ ∀ v, Whole inputs env b ws v →
    ∀ a ∈ ws, Agreement env (Procedure env b a) w v

theorem per_body (h : Regular inputs env b ws) :
    PrincipalType inputs (fun w _ => Joint env b w ws) env () ↔ Uniform inputs env b ws := by
  constructor
  · rintro ⟨ds,⟨⟨w,hw,ok⟩,fixed⟩,allowed⟩
    refine ⟨w,whole_iff.mpr ⟨hw,ds,ok⟩,?_⟩
    intro v next
    obtain ⟨hv,j⟩ := whole_iff.mp next
    apply (factors ws h hw hv ⟨ds,ok⟩ j).mp
    intro xs ys p q
    rw [(fixed w () _ hw p).2,(fixed v () _ hv q).2]
    exact ⟨rfl,allowed⟩
  · rintro ⟨w,whole,fixed⟩
    obtain ⟨hw,ds,ok⟩ := whole_iff.mp whole
    have agree (v ys) (hv : inputs v) (j : Joint env b v ws ys) :=
      (factors ws h hw hv ⟨ds,ok⟩ ⟨ys,j⟩).mpr (fixed v (whole_iff.mpr ⟨hv,ys,j⟩)) ds ys ok j
    exact ⟨ds,⟨⟨w,hw,ok⟩,fun v _ ys hv j => ⟨rfl,(agree v ys hv j).1.symm⟩⟩,(agree w ds hw ok).2⟩

theorem uniform_order (eq : EqualMembers ws vs) :
    Uniform inputs env b ws.toList ↔ Uniform inputs env b vs.toList := by
  unfold EqualMembers at eq
  simp only [Uniform,Whole,Array.mem_toList,eq]

end ViveProofs.Inference.Bodies.Group
