-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider
import ViveProofs.Lists
import ViveProofs.Except

/-! A stored sum may reorder constructors. It retains the instantiated
    Core payload within each constructor and uses one vacant result. -/
namespace ViveProofs.Surface.ProviderVariants
open Vive.Surface.Provider
open Vive.Core (Ty)

abbrev Arm := String × Array Ty

def instantiated (n : Nominal) (args : List Ty) : List Arm :=
  n.alternatives.map fun (tag,fields) => (tag,(fields.map (·.subst (n.params.zip args))).toArray)

private def fits (n : Nominal) (args : List Ty) (arm : Arm) :=
  ∃ fields, n.alternatives.lookup arm.1 = some fields ∧
    (fields.map (·.subst (n.params.zip args))).toArray = arm.2

private theorem permutation (n : Nominal) (args : List Ty) (arms : List Arm) (distinct : (arms.map Prod.fst).Nodup) :
    (n.alternatives.length = arms.length ∧ ∀ a ∈ arms, fits n args a) ↔ arms.Perm (instantiated n args) := by
  constructor
  · rintro ⟨length,check⟩
    have unique : arms.Nodup := List.Pairwise.imp
      (fun ne eq => ne (congrArg Prod.fst eq)) (List.pairwise_map.mp distinct)
    refine Lists.perm_of_bounded_subset unique ?_ (by simp [instantiated,length])
    rintro ⟨tag,types⟩ present
    obtain ⟨fields,hit,eq⟩ := check _ present
    exact List.mem_map.mpr ⟨_,Lists.lookup_mem hit,Prod.ext rfl eq⟩
  · intro order
    have unique : (n.alternatives.map Prod.fst).Nodup := by
      simpa [instantiated,List.map_map,Function.comp_def] using (order.map Prod.fst).nodup distinct
    refine ⟨by simpa [instantiated] using order.length_eq.symm,?_⟩
    rintro ⟨tag,types⟩ present
    obtain ⟨⟨key,fields⟩,member,eq⟩ := List.mem_map.mp (order.subset present)
    obtain ⟨rfl,shape⟩ := Prod.mk.inj eq
    exact ⟨fields,(Lists.lookup_iff unique).mpr member,shape⟩

private theorem loop {step : Arm → Unit → Except String (ForInStep Unit)}
    (each : ∀ a r, step a () = .ok r ↔ fits n args a ∧ r = .yield ()) (arms : List Arm) :
    forIn arms () step = .ok () ↔ ∀ a ∈ arms, fits n args a := by
  induction arms with
  | nil => simp [pure,Except.pure]
  | cons a rest ih =>
    rw [List.forIn_cons,except_bind_ok_iff]
    simp [each,and_assoc,exists_and_left,ih]

private theorem checked {step : Arm → Unit → Except String (ForInStep Unit)}
    (output : StoredVariant) (arms : Alternatives)
    (each : ∀ a r, step a () = .ok r ↔ fits n args a ∧ r = .yield ()) :
    (forIn arms () step >>= fun _ => pure output) = .ok v ↔
      (∀ a ∈ arms.toList, fits n args a) ∧ v = output := by
  rw [←Array.forIn_toList,except_bind_ok_iff]
  constructor
  · rintro ⟨⟨⟩,valid,ret⟩
    exact ⟨(loop each _).mp valid,(Except.ok.inj ret).symm⟩
  · rintro ⟨valid,rfl⟩
    exact ⟨(),(loop each _).mpr valid,rfl⟩

def vacant (p : Procedure) := p.formals.toArray.zipIdx.filter fun (f,_) => !f.entry

def Output (f : Formal) (n : Nominal) (args : List Ty) :=
  f.ok ∧ f.err = false ∧ hasLoan f = false ∧ n.alternatives ≠ [] ∧ n.params.length = args.length

def projection (f : Formal) (i : Nat) (n : Nominal) (arms : Alternatives) : StoredVariant :=
  ⟨i,f.ty,arms,n.uses.contains "copy" && n.uses.contains "forget"⟩

private theorem projected {arms : Alternatives} (distinct : (arms.toList.map Prod.fst).Nodup)
    (out : vacant p = #[(f,i)]) (ty : f.ty = .named name args) (found : c.findNominal name = .ok n) :
    storedVariant c p arms = .ok v ↔
      Output f n args ∧ arms.toList.Perm (instantiated n args) ∧ v = projection f i n arms := by
  rw [←permutation n args _ distinct]
  unfold storedVariant
  dsimp only
  rw [←vacant,out]
  conv => lhs; lhs; whnf
  rw [ty]
  change (c.findNominal name >>= _) = .ok v ↔ _
  rw [found]
  have allowed : (f.ok && !f.err && !hasLoan f && !n.alternatives.isEmpty && n.params.length == args.length) = true ↔
      Output f n args := by simp [Output,and_assoc]
  dsimp only [bind,Except.bind,pure,Except.pure]
  by_cases ok : Output f n args
  · rw [if_pos (allowed.mpr ok)]
    simp only [beq_iff_eq,Array.length_toList,projection,ty]
    by_cases len : n.alternatives.length = arms.size
    · simp only [ok,len,↓reduceIte,true_and]
      apply checked
      rintro ⟨tag,types⟩ move
      dsimp only [fits,Vive.Analysis.Associations.ofList]
      cases hit : n.alternatives.lookup tag with
      | none => simp
      | some fields =>
        by_cases shape : (fields.map (·.subst (n.params.zip args))).toArray = types <;>
          simp [shape] <;> exact eq_comm
    · simp [ok,len]
  · rw [if_neg (mt allowed.mp ok)]
    simp [ok]

private theorem identified (h : storedVariant c p arms = .ok v) :
    ∃ f i name args n, vacant p = #[(f,i)] ∧ f.ty = .named name args ∧ c.findNominal name = .ok n := by
  unfold storedVariant at h
  dsimp only at h
  rw [←vacant] at h
  cases out : vacant p with
  | mk xs =>
    rw [out] at h
    cases xs with
    | nil => contradiction
    | cons row tail =>
      obtain ⟨f,i⟩ := row
      cases tail with
      | cons => contradiction
      | nil =>
        conv at h => lhs; whnf
        cases kind : f.ty <;> rw [kind] at h <;> try contradiction
        rename_i name args
        change (c.findNominal name >>= _) = .ok v at h
        obtain ⟨n,found,_⟩ := except_bind_ok_iff.mp h
        exact ⟨f,i,name,args,n,rfl,kind,found⟩

/-- One success-only unloaned result carries the requested arms in caller
    order. The catalog supplies its copy and forget permissions. -/
def Matches (c : Catalog) (p : Procedure) (arms : Alternatives) (v : StoredVariant) :=
  ∃ f i name args n, vacant p = #[(f,i)] ∧ f.ty = .named name args ∧ c.findNominal name = .ok n ∧
    Output f n args ∧ arms.toList.Perm (instantiated n args) ∧ v = projection f i n arms

theorem stored_iff {arms : Alternatives} (distinct : (arms.toList.map Prod.fst).Nodup) :
    storedVariant c p arms = .ok v ↔ Matches c p arms v := by
  constructor
  · intro h
    obtain ⟨f,i,name,args,n,out,kind,found⟩ := identified h
    exact ⟨f,i,name,args,n,out,kind,found,(projected distinct out kind found).mp h⟩
  · rintro ⟨_,_,_,_,_,out,kind,found,valid⟩
    exact (projected distinct out kind found).mpr valid

theorem selected {arms : Alternatives} (distinct : (arms.toList.map Prod.fst).Nodup)
    (receipt : bindSelected c name p inputs (.variant arms) = .ok plan) :
    ∃ v, plan.stored = some v ∧ Matches c p arms v := by
  unfold bindSelected at receipt
  obtain ⟨_,_,done⟩ := except_bind_ok_iff.mp receipt
  obtain ⟨_,_,done⟩ := except_bind_ok_iff.mp done
  split at done
  · obtain ⟨_,_,done⟩ := except_bind_ok_iff.mp done
    obtain ⟨v,read,ret⟩ := except_bind_ok_iff.mp done
    cases Except.ok.inj ret
    exact ⟨v,rfl,(stored_iff distinct).mp read⟩
  · contradiction

end ViveProofs.Surface.ProviderVariants
