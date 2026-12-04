-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Term
import ViveProofs.Inference.Bodies.Conversions.Phases
import ViveProofs.Inference.Bodies.Blocks.Body

/-! A statement changes its lexical frame, and each
    following statement sees that frame in the same
    assignment. Suggestions travel with the typing. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


abbrev Flow := fun q z cs => Moves q z cs .block

theorem stable (h : Moves q z cs (.within level)) : config z = config q := by
  have eq := Blocks.stable h.same
  exact eq

structure Entry (lang : Heads) (q : Problem) : Prop where
  context : Input lang q
  result : Ordinary q.env q.result
  settled : q.pending.isEmpty = true

theorem Entry.after (s : Entry lang q) (h : Moves q z cs (.within level)) : Entry lang z := by
  have hr : z.result = q.result := h.same.result
  have closed : z.pending.isEmpty = q.pending.isEmpty := h.same.settled
  exact ⟨s.context.after h,by rw [h.env,hr]; exact s.result,closed.trans s.settled⟩

theorem Entry.plain (s : Entry lang q) : Blocks.Entry lang.procedure q := ⟨s.context.base,s.result,s.settled⟩

abbrev Tracks (q : Problem) (ctx : Assignment → γ) (spec_ : Policy γ (α × World)) (act : Solve α) :=
  Describes (output α) q ctx spec_ (observe act q) .block

theorem Tracks.congr {act : Solve α} (h : Tracks q ctx law act)
    (eqv : ∀ σ t ds, law (ctx σ) t ds ↔ law' (ctx' σ) t ds) :
    Tracks q ctx' law' act := Describes.congr h eqv

theorem Tracks.lift (h : Blocks.Tracks q ctx law act) : Tracks q ctx (plain law) act := Conversions.lift h

theorem failed (run : op q = .error msg z) (no : ∀ σ t ds, Model q.store σ → ¬law (ctx σ) t ds) :
    Tracks q ctx law op := by
  unfold Tracks
  rw [Blocks.observe_error run]
  exact no

def retains (rule : Policy World α) : Policy World (α × World) :=
  fun w out ds => rule w (out.1.1,out.2) ds ∧ out.1.2 = w

theorem retains_world {op : Solve α} (ctx : Input lang q)
    (h : Describes (unchanged α) q (world q) law (op q)) : Tracks q (world q) (retains law) op := by
  unfold Tracks
  cases run : op q with
  | error =>
    rw [run] at h
    rw [Blocks.observe_error run]
    exact fun σ v ds model src => h σ (v.1.1,v.2) ds model src.1
  | ok val z =>
    rw [run] at h
    rw [Blocks.observe_ok run]
    obtain ⟨cs,hs,gen⟩ := h
    have same := gen.move.world
    refine ⟨cs,hs,⟨gen.move.block,⟨(ctx.after gen.move).captures,gen.scoped⟩,?_,?_⟩,gen.records⟩
    · exact fun σ m => ⟨gen.sound m,congrFun same σ⟩
    rintro σ ⟨⟨x,w⟩,opts⟩ ds model ⟨ok,eq⟩
    obtain ⟨τ,sat,agree,read,vals,uses⟩ := gen.complete model ok
    have frame_ := (congrFun same τ).trans ((ctx.captures σ τ agree).trans eq.symm)
    exact ⟨τ,sat,agree,Prod.ext (Prod.ext read frame_) vals,uses⟩

def forget (law : Policy γ (α × World)) : Policy γ α := fun g v ds => ∃ w, law g ((v.1,w),v.2) ds

theorem Tracks.forget {op : Solve α} (track : Tracks q ctx law op) :
    Describes (unchanged α) q ctx (Scripts.forget law) (op q) .block := by
  unfold Tracks at track
  cases run : op q with
  | error =>
    rw [Blocks.observe_error run] at track
    rintro σ ⟨v,hs⟩ ds model ⟨w,src⟩
    exact track σ ((v,w),hs) ds model src
  | ok val z =>
    rw [Blocks.observe_ok run] at track
    obtain ⟨cs,hs,gen⟩ := track
    refine ⟨cs,hs,⟨gen.move,⟨trivial,gen.scoped⟩,fun σ h => ⟨world z σ,gen.sound h⟩,?_⟩,gen.records⟩
    rintro σ ⟨v,items⟩ ds model ⟨w,src⟩
    obtain ⟨τ,sat,agree,eq,opts,uses⟩ := gen.complete model src
    have val_ : val = v := (Prod.mk.inj eq).1
    exact ⟨τ,sat,agree,Prod.ext val_ opts,uses⟩

end ViveProofs.Inference.Bodies.Conversions.Scripts
