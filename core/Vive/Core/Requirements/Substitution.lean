-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Permissions
import Vive.Core.Typing.FieldSubstitution

/-! Structural permission inference reports the parameter names it actually
    reads. Supplying the corresponding duties on their arguments justifies
    the instantiated type, including recursive nominal fields. -/
namespace Vive.Core.Requirements

open Typing (Component FieldsTyped Formed Representation Nominal)

private theorem invariant {holds : Ty → Prop} (size : Typing.Nominals.Admitted rs) (kind : k ≠ Property.cObject)
    (start : holds t) (rule : ∀ u, holds u → ∃ xs, k.children rs u = some xs ∧ ∀ c ∈ xs, holds c) : Valid rs k t := by
  classical
  obtain ⟨_,_,rank,cap⟩ := size.ranks
  obtain ⟨domain,member,closed⟩ := Typing.Nominals.finite rank cap [(k,t)]
  let set := Std.HashSet.ofList (domain.filter (fun x => decide (x.1 = k ∧ holds x.2)))
  have pick (v) : v ∈ set ↔ v ∈ domain ∧ v.1 = k ∧ holds v.2 := by
    simp [set,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  apply validates (ps:=set) ?_ ((pick _).mpr ⟨member List.mem_cons_self,rfl,start⟩) kind
  intro v h
  obtain ⟨hit,e,hold⟩ := (pick v).mp (Std.HashSet.mem_toList.mp h)
  obtain ⟨cs,ok,all⟩ := rule _ hold
  refine ⟨cs,by rwa [e],fun u m => (pick _).mpr ⟨?_,e,all _ m⟩⟩
  exact closed _ hit u (by rw [e,ok];exact m)

variable {bs : List (String × Ty)}

private theorem transport {d : Property} (typed : ∀ r ∈ rs, Nominal rs r) (rep : Representation rs ps t)
    (notVar : ∀ n, t ≠ .var n) (read : d.children rs t = some xs) :
    d.children rs (t.subst bs) = some (xs.map (·.subst bs)) := by
  cases t
  case named name ts =>
    obtain ⟨r,fs,found,sub,sel⟩ := Typing.Nominals.named_fields read
    obtain ⟨_,lookup,size,_⟩ := rep.nominal
    cases Option.some.inj (lookup.symm.trans found)
    rw [sel] at read
    cases Option.some.inj read
    simp only [Ty.subst,sel,List.map_map,Function.comp_def,Option.some.injEq]
    apply List.map_congr_left
    intro f hf
    exact ((typed _ (findDecl?_member found).1).2.2.2 f (sub hf)).composes ts size bs
  case var n => exact (notVar _ rfl).elim
  all_goals cases d <;> cases read <;> simp only [Ty.subst] <;> rfl

private theorem descend {d : Property} (typed : ∀ r ∈ rs, Nominal rs r) (rep : Representation rs ps t)
    (read : d.children rs t = some xs) (m : u ∈ xs) : Representation rs ps u := by
  have mem : u ∈ (d.children rs t).getD [] := by rw [read];exact m
  cases t
  case named name ts =>
    obtain ⟨r,lookup,size,args⟩ := rep.nominal
    obtain ⟨decl,known,field,hf,rfl⟩ := Typing.Nominals.named_children mem
    cases Option.some.inj (known.symm.trans lookup)
    exact ((typed _ (findDecl?_member lookup).1).2.2.2 field hf).representation.substitute (.zip size args)
  all_goals cases d <;> try contradiction
  all_goals rw [List.mem_singleton.mp mem]
  all_goals rcases rep with loan | ⟨_,h⟩
  all_goals first | contradiction | (cases h; exact .inr ⟨_,by assumption⟩)

/-- Only the declared parameters actually inspected by the projection need
    the permission. A phantom argument can have an unrelated representation. -/
theorem specialize (admit : Typing.Nominals.Admitted rs) (typed : ∀ r ∈ rs, Nominal rs r)
    (source : Representation rs ps t) (kind : k ≠ Property.cObject) (read : k.parameters rs t = some deps)
    (args : ∀ n ∈ ps, n ∈ deps → Valid rs k ((Ty.var n).subst bs)) : Valid rs k (t.subst bs) := by
  let states := fun u => Valid rs k u ∨
    ∃ v, Component rs k t v ∧ Representation rs ps v ∧ Valid rs k v ∧ u = v.subst bs
  have keep {u} (ok : Valid rs k u) : ∃ xs, k.children rs u = some xs ∧ ∀ c ∈ xs, states c := by
    obtain ⟨xs,h,all⟩ := ok.children
    exact ⟨xs,h,fun c m => .inl (all c m)⟩
  apply invariant (holds := states) admit kind (.inr ⟨t,.here,source,by simp [Valid,read],rfl⟩)
  rintro u (ok | ⟨v,path,rep,ok,rfl⟩)
  · exact keep ok
  by_cases leaf : ∃ n, v = .var n
  · obtain ⟨n,rfl⟩ := leaf
    exact keep (args n rep.variable (observed read kind path))
  obtain ⟨cs,edge,all⟩ := ok.children
  refine ⟨_,transport typed rep (fun n h => leaf ⟨n,h⟩) edge,fun c m => ?_⟩
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  exact .inr ⟨_,.child path edge h,descend typed rep edge h,all _ h,rfl⟩

end Vive.Core.Requirements
