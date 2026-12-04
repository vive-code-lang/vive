-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Affine.Calls
import ViveProofs.Renderer.Views.Affine.Access

/-! Compose the replay of each lap, retaining partial state after a refusal. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine C.Views.Program
open C.Views.Mapping (Timed)
variable {w : Worker} {s base : Slots} {heap : Heap} {find : Resolver} {ks : List Saved}

private theorem similar_plain {b c : Block} (h : Similar g vars env b c) (a : Plain b) : Plain c := by
  rcases h with rfl|h
  · exact a
  unfold relaxed at h
  split at h <;> first | rfl | contradiction

private theorem cost (a : Action) : (a.run k host vars s heap).steps = 1 := by
  unfold Action.run; split <;> rfl

private theorem seen (a : Action) (h : (a.run k host vars s heap).result = some f) :
    (a.block k).eval vars s heap host = some (.running f) := by
  unfold Action.run at h
  split at h
  · cases h; assumption
  · contradiction

private theorem point {a : Action} (hit : w.fetch l = some b) (ok : Plain b)
    (same : (a.block k).eval w.vars s heap = b.eval w.vars s heap) :
    Passage find Packed.portable (a.run k Packed.portable w.vars s heap).steps (.go w ⟨l,s,heap⟩ ks)
      (toFrame w ks (a.run k Packed.portable w.vars s heap).result) := by
  rw [cost]
  have local_ : ClosedAt find w l := Mapping.localRow hit (by intro p bad; subst b; contradiction)
  refine .step local_ ?_
  simp only [Action.run,same]
  cases b <;> try contradiction
  all_goals simp only [advance,Program.ordinary,C.Views.step,hit,Option.some_bind,Block.eval,Option.bind_eq_bind]
  case assign p e dest =>
    cases value (lookup w.vars s) e
    · exact .done
    · rename_i t
      simp only [Option.some_bind]
      cases putWord w.vars s p t <;> exact .done
  case byte a t => cases access w.vars a t s heap <;> exact .done
  case packed t => cases packed Packed.portable w.vars s heap t <;> exact .done

def terminal (w : Worker) (label : String) (stack : List Saved) : Option End → Next
  | none => .undefined
  | some (.exit f) => .go w f stack
  | some (.more t m) => .go w ⟨label,t,m⟩ stack

structure Through (find : Resolver) (w : Worker) (ks : List Saved) (g : Guard) (base : Slots)
    (j : Nat) (i : UInt64) (last : String) (start : Next) (run : Timed End) : Prop where
  pass : Passage find Packed.portable run.steps start (terminal w last ks run.result)
  fresh : ∀ {t m}, run.result = some (.more t m) → Stable g w.vars base t ∧ readWord t j = some (i+1)

private theorem chain {last : String} {out : Timed Frame} {rest : Slots → Heap → Timed End}
    (seg : Passage find Packed.portable out.steps start (toFrame w ks out.result))
    (ih : ∀ f, out.result = some f → Through find w ks g base j i last (.go w ⟨k,f.slots,f.heap⟩ ks) (rest f.slots f.heap)) :
    Through find w ks g base j i last start (out.bind (next k rest)) := by
  cases e : out.result <;> rw [e] at seg <;> simp only [Timed.bind,e]
  · exact ⟨seg,by intro _ _ h; cases h⟩
  · rename_i f
    cases f with
    | mk l s m =>
      by_cases eq : l=k
      · subst l
        have tail := ih _ e
        simp only [next,if_true]
        exact ⟨seg.then_ tail.pass,tail.fresh⟩
      · simp only [next,eq,if_false,Timed.charge,Nat.zero_add]
        exact ⟨seg,by intro _ _ h; cases h⟩

theorem traverse (path : Sequence find w l xs) (ok : path.check g j env) (active : Active g w.vars base count)
    (live : i.toNat < count.toNat) (stable : Stable g w.vars base s) (init : Holds env base s i) :
    Through find w ks g base j i path.last (.go w ⟨l,s,heap⟩ ks) (path.run Packed.portable s heap) := by
  induction path generalizing env heap s with
  | stop k =>
    refine ⟨.done,?_⟩
    intro _ _ h
    cases h
    exact ⟨stable,by simpa using init j advanced ok⟩
  | jump row path ih =>
    have rest := ih (heap:=heap) ok stable init
    refine ⟨.step (Mapping.localRow row (by simp)) ?_,rest.fresh⟩
    simpa only [advance,Program.ordinary,C.Views.step,row,Option.some_bind,Block.eval,Option.pure_def,Option.getD_some,
      Sequence.last,Sequence.run,Timed.next] using rest.pass
  | row cold k a can hit _ _ path ih =>
    obtain ⟨similar,stay,tail⟩ := ok
    have p := plain (k:=k) can
    refine chain (point hit (similar_plain similar p) (similar_ok active stable live init similar)) ?_
    intro f got
    exact ih tail (stable.trans (inputs p (seen a got) stay)) (revise_ok p (seen a got) init)
  | invoke _ _ hit _ child path ih =>
    obtain ⟨stay,tail⟩ := ok
    exact chain (invoke child hit) fun _ hit => ih tail (stable.trans (returnedKeys hit stay)) (returnedForms hit init)

theorem cost_bind {f : α → Timed β} (t : Timed α) : t.steps ≤ (t.bind f).steps := by
  unfold Timed.bind; split
  · exact Nat.le_refl _
  · simp [Timed.charge]

theorem lapCosts (path : Sequence find w l xs) (ok : path.check g j (seed w.vars g j)) :
    0 < (path.run host s heap).steps := by
  cases path with
  | stop _ => simp [Sequence.check,seed,col,advanced] at ok
  | jump _ _ => exact Nat.succ_pos _
  | row _ k a _ _ _ _ _ =>
    unfold Sequence.run
    exact Nat.lt_of_lt_of_le (by rw [cost]; decide) (cost_bind _)
  | invoke _ _ _ _ child _ =>
    unfold Sequence.run
    refine Nat.lt_of_lt_of_le ?_ (cost_bind _)
    unfold Child.run
    split <;> exact Nat.succ_pos _

end ViveProofs.Renderer.Views.Affine
