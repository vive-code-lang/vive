-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Procedure
import ViveProofs.Inference.Bodies.Checking.Infer

/-! Every successful row checks the entry contract
    available at that row. A group whose contracts are
    initially available admits the same construction. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

open Group (Supported)
open ViveProofs.Effects.Generation (Sequence)

def Active (permit : Token → Prop) (q : Problem) : List Work → Prop
  | [] => True
  | w::ws => Supported permit q w ∧ ∀ row z, infer w q = .ok row z → Active permit z ws

theorem active (ws : List Work) (given_ : ∀ w ∈ ws, Supported permit q w) : Active permit q ws := by
  induction ws generalizing q with
  | nil => trivial
  | cons a xs ih =>
    refine ⟨given_ a (.head _),fun _ _ ok => ih ?_⟩
    intro b mem
    have k := (Persistence.infer_keeps a).success ok
    obtain ⟨⟨f,t,entry⟩,body⟩ := given_ b (.tail _ mem)
    exact ⟨⟨f,t,Checking.grow entry k⟩,by rw [k.env];exact body⟩

theorem visited (read_ : Sequence infer ws q rows z) (forms : Checking.Shapes permit q ws) : Active permit q ws := by
  induction read_ with
  | nil => trivial
  | cons run rest ih =>
    refine ⟨(forms _ (.head _)).supported run,?_⟩
    intro r u second
    cases (EStateM.Result.ok.inj (second.symm.trans run)).2
    exact ih (forms.next run)

theorem ignore_map {act : Solve α} (f : α → β) (h : Describes (ignored α) q ctx form (act q) phase) :
    Describes (ignored β) q ctx form ((f <$> act) q) phase := by
  change Describes _ _ _ _ (EStateM.map f act q) _
  rw [EStateM.map]
  cases run : act q <;> rw [run] at h
  case error => exact h
  obtain ⟨cs,hs,s⟩ := h
  exact ⟨cs,hs,⟨s.move,s.values.result,s.values.sound,s.values.complete⟩,s.records⟩

theorem list_rows (ws : List Work) (ready : Entry lang q) (enable : Active lang.allowed q ws) :
    Describes (ignored _) q (world q) (language (effective lang.target q) ws) (ws.mapM infer q) .group := by
  induction ws generalizing q with
  | nil =>
    have r := defines_value (decoder := ignored (List Inferred)) (ctx := world q)
      (x := []) (select := fun _ => ()) (Change.quiet ready.inputs.ready rfl rfl rfl).group
      (fun _ h => h) trivial (fun _ => rfl)
    exact (lift r).congr (by simp [plain,Rule.value,language,empty])
  | cons w ws ih =>
    rw [List.mapM_cons]
    let tail : Policy (World × Unit) Unit := fun g => language (effective lang.target q) ws g.1
    have right (x z cs hs) (read_ : infer w q = .ok x z)
        (h : Issued (ignored Inferred) q (world q) (ruleOf (effective lang.target q) w) x z cs hs .group) :
        Describes (ignored (List Inferred)) z (extended (world q) (ignored Inferred) x) tail
          ((List.cons x <$> ws.mapM infer) z) .group := by
      have more := ih (ready.after h.move) (enable.2 x z read_)
      exact (ignore_map (List.cons x) more).congr (by simp [tail,extended,language,same_joint h.move])
    have all := Describes.bind_run (next := fun x => List.cons x <$> ws.mapM infer) ready.inputs.captures
      (procedure ready enable.1) right
    exact all.congr (by simp [chain,tail,language,cons,ruleOf])

abbrev Builds (q : Problem) (law : Law) (ws : Array Work) :=
  Describes (ignored _) q (world q) (language law ws.toList) (ws.mapM infer q) .group

theorem builds (ws : Array Work) (ready : Entry lang q) (all : Active lang.allowed q ws.toList) :
    Builds q (effective lang.target q) ws := by
  unfold Builds
  rw [Array.mapM_eq_mapM_toList]
  exact ignore_map _ (list_rows ws.toList ready all)

theorem generated {ws : Array Work} (ready : Entry lang q) (forms : Checking.Shapes lang.allowed q ws.toList)
    (ok : ws.mapM infer q = .ok rows z) :
    Builds q (effective lang.target q) ws ∧ Checking.HeadersAt z ws.toList := by
  have s := Sequence.array ok
  exact ⟨builds ws ready (visited s forms),(Checking.collect s forms).entries⟩

structure Profile (lang : Heads) (q : Problem) (ws : Array Work) : Prop where
  entry : Entry lang q
  rows : ∀ w ∈ ws, Supported lang.allowed q w

theorem generates (p : Profile lang q ws) : Builds q (effective lang.target q) ws :=
  builds ws p.entry (active _ (by simpa using p.rows))

end ViveProofs.Inference.Bodies.Conversions.Groups
