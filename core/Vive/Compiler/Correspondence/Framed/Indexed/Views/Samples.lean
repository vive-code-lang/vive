-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Serial
import Vive.Compiler.Correspondence.Framed.Indexed.Samples

/-! Pair each subscript in the source expression with the concrete
    value evaluated at its own lexical boundary. The visits are
    separated by nonempty effect histories in source order. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference
open Frame.Order.Serial (Visit Entry Stack)

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker root : Entry σ} {first : Index} {rest : List Index} {old finish : Visit σ} {x : Sample σ}

theorem Trace.unpack (trail : Trace p policy oracle worker stop (key first) (keys first rest key) old k vals finish) :
    ∃ tail_ : List (Sample σ), tail_.map Sample.input = rest ∧ vals = places first.fields (tail_.map Sample.step) ∧
      Samples p policy oracle worker (⟨first,old,k⟩::tail_) := by
  induction rest generalizing first old k vals with
  | nil =>
    have seen : Sample.actual p policy oracle worker ⟨first,old,k⟩ := trail.start
    refine ⟨[],rfl,?_,Samples.one seen⟩
    simp only [keys,List.map_nil,places] at trail ⊢
    split at trail <;> rename_i empty <;> simp only [empty,Bool.false_eq_true,↓reduceIte]
    · cases trail; rfl
    · cases trail with
      | then_ _ _ _ rest => cases rest; rfl
  | cons i xs ih =>
    change Trace _ _ _ _ _ _ (⟨first.fields,some (key i)⟩::keys i xs key) _ _ _ _ at trail
    cases trail with
    | then_ here pos ordered more =>
      obtain ⟨tail_,src,selected,seen⟩ := ih (first:=i) more
      refine ⟨⟨i,_,_⟩::tail_,by simp [src],?_,seen.add ⟨here,pos⟩ ordered⟩
      rw [selected]
      rfl

def Selection.head (sel : Selection σ) (r : Request) := Sample.mk r.first sel.prior sel.index

/-- The array indices and field names used to interpret the first
    row are exactly those in the original expression. -/
theorem Lookup.authored {site : Query} (loc : Located site p worker.proc r) (h : Lookup p policy oracle worker r c sel finish) :
    ∃ tail_ : List (Sample σ), let all := sel.head r::tail_
      all.map (·.input.expr) = site.path.coordinates ∧ all.map (·.input.fields) = site.path.selectors ∧
      sel.parts = places r.first.fields (tail_.map Sample.step) ∧
      (∀ x ∈ all, x.input.coordinate.Known p.script x.input.value) ∧ Samples p policy oracle worker all := by
  obtain ⟨rest,order,vals,seen⟩ := h.trail.unpack
  have same : (sel.head r::rest).map Sample.input = r.indices := by simp [Selection.head,Subscripts.indices,order]
  obtain ⟨positions,names,known⟩ := loc.toOrdered.authored same
  exact ⟨rest,positions,names,vals,known,seen⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Views
