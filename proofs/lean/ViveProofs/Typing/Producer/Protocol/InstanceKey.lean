-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Disposal.Admission
import ViveProofs.Wire.Decimal

/-! The selected key and the actual free arguments identify a checked invocation. -/
namespace Vive.Core.AdmissionInstances
open Typing.Nominals (parts terms mem_terms self smaller)
open TypeBindings (substTuple)
open TypeGrowth (parameters parameter_iff)

private theorem subst_type (t : Ty)
    (undo : ∀ x ∈ parameters t, ((Ty.var x).subst a).subst b = (Ty.var x).subst env) :
    (t.subst a).subst b = t.subst env := by
  have sub : ∀ c ∈ parts t, (c.subst a).subst b = c.subst env := by
    intro c hc
    apply subst_type
    intro x hx
    exact undo x (parameter_iff.mpr (mem_terms.mpr (.inr ⟨c,hc,parameter_iff.mp hx⟩)))
  cases t
  case var name => exact undo name (parameter_iff.mpr (self _))
  case named name args =>
    simp only [Ty.subst,List.map_map]
    congr 1
    exact List.map_congr_left sub
  all_goals simp only [Ty.subst,Ty.withInner] <;> congr 1 <;> exact sub _ List.mem_cons_self
termination_by sizeOf t
decreasing_by exact smaller hc

private theorem inverse (assign : String → Ty) {ks vs : List String} (len : ks.length = vs.length)
    (nd : vs.Nodup) (hit : x ∈ ks) :
    ∃ y ∈ vs, (ks.zip (vs.map Ty.var)).lookup x = some (.var y) ∧
      (vs.zip (ks.map assign)).lookup y = some (assign x) := by
  induction ks generalizing vs with
  | nil => simp at hit
  | cons k ks ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      by_cases eq : x = k
      · subst x
        exact ⟨v,List.mem_cons_self,by simp,by simp⟩
      obtain ⟨apart,tail_⟩ := List.nodup_cons.mp nd
      obtain ⟨y,hy,l,r⟩ := ih (by simpa using len) tail_ ((List.mem_cons.mp hit).resolve_left eq)
      have ne : y ≠ v := fun h => apart (h ▸ hy)
      refine ⟨y,List.mem_cons_of_mem _ hy,?_,?_⟩
      · simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using l
      · simpa [List.lookup,beq_eq_false_iff_ne.mpr ne] using r

/-- Ordered free arguments reconstruct a tuple from any distinct names
    used to represent that tuple's parameters. -/
private theorem subst_rename (ts : List Ty) (labels : List String) (env : List (String × Ty))
    (count : (freeParams ts).length = labels.length) (unique : labels.Nodup) :
    substTuple (substTuple ts ((freeParams ts).zip (labels.map Ty.var)))
      (labels.zip (substTuple (freeTypes ts) env)) = substTuple ts env := by
  unfold substTuple
  rw [List.map_map]
  apply List.map_congr_left
  intro t hit
  by_cases concrete : ts.all TypeGrowth.isGround
  · have h := List.all_eq_true.mp concrete t hit
    simp [TypeGrowth.ground h]
  apply subst_type
  intro n hn
  have covered : n ∈ freeParams ts := by
    rw [freeParams,if_neg concrete]
    exact (mem_eraseDups ..).mpr (List.mem_flatMap.mpr ⟨t,hit,hn⟩)
  obtain ⟨v,_,one,two⟩ := inverse (fun x => (Ty.var x).subst env) count unique covered
  simp only [Ty.subst] at two
  simp only [Ty.subst,one,Option.getD_some,freeTypes,List.map_map,Function.comp_def,two]

private theorem labels_distinct (n : Nat) : ((List.range n).map toString).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (List.nodup_range (n := n))
  intro a b ne eq
  apply ne
  have := congrArg String.toNat? eq
  simpa [(ViveProofs.Wire.Numeral.rendered a).parse, (ViveProofs.Wire.Numeral.rendered b).parse] using this

/-- Assigning the ordered free operands their actual types in the canonical
    key gives the same tuple as substituting directly in the written call. -/
theorem canonical_subst (i : ProcInstance) (env : List (String × Ty)) :
    substTuple (canonical i).types
      (((List.range (freeParams i.types).length).map toString).zip (substTuple (freeTypes i.types) env)) =
      substTuple i.types env := by
  have inverse := subst_rename i.types ((List.range (freeParams i.types).length).map toString) env
    (by simp) (labels_distinct _)
  unfold canonical
  dsimp only
  split
  · rename_i h
    simpa [List.isEmpty_iff.mp h,substTuple,Ty.subst_empty] using inverse
  · exact inverse

theorem canonical_undo (i : ProcInstance) :
    substTuple (canonical i).types (((List.range (freeParams i.types).length).map toString).zip (freeTypes i.types)) =
      i.types := by
  simpa [substTuple,Ty.subst_empty] using canonical_subst i []

/-- Calls sharing a key may use different parameter names. Equal
    residual arguments after substitution select the same whole tuple. -/
theorem canonical_actual (same : canonical i = canonical j)
    (args : substTuple (freeTypes i.types) a = substTuple (freeTypes j.types) b) :
    substTuple i.types a = substTuple j.types b := by
  have arity := congrArg List.length args
  simp only [substTuple,freeTypes,List.length_map] at arity
  rw [←canonical_subst i a,←canonical_subst j b,same,arity,args]

theorem canonical_reflects (same : canonical i = canonical j)
    (args : freeTypes i.types = freeTypes j.types) : i = j := by
  have keeps (i : ProcInstance) : (canonical i).name = i.name := by
    unfold canonical
    dsimp only
    split <;> rfl
  have names := (keeps i).symm.trans ((congrArg ProcInstance.name same).trans (keeps j))
  have types : i.types = j.types := by
    have actual := canonical_actual (a := []) (b := []) same (by rw [args])
    simpa [substTuple,Ty.subst_empty] using actual
  cases i
  cases j
  cases names
  cases types
  rfl

/-- Every lookup resolves to an issued symbol with the same key. -/
theorem Aliases.index_witness {xs : List (ProcInstance × String)}
    (chosen : (index xs).lookup i = some n) : ∃ j, (j,n) ∈ xs ∧ canonical j = canonical i := by
  cases exact_ : xs.lookup i with
  | some dest =>
    cases Option.some.inj ((index_exact exact_).symm.trans chosen)
    exact ⟨i,Disposal.alias_member exact_,rfl⟩
  | none =>
    simp only [index,Analysis.Associations.ofList,exact_,Option.orElse,deferredIndex,Thunk.get] at chosen
    split at chosen
    · cases chosen
    obtain ⟨⟨j,k⟩,at_,eq⟩ := List.mem_map.mp (Disposal.alias_member chosen)
    obtain ⟨keys,rfl⟩ := Prod.mk.inj eq
    exact ⟨j,at_,keys⟩
end Vive.Core.AdmissionInstances
