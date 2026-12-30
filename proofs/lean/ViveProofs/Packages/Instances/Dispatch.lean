-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances.Permission
import Vive.Core.CallEffects.Open
import Vive.Core.Check.MethodNames
import Vive.Core.TypeBindingsProof
import Vive.Core.TypeGrowth.Assignments

/-! A concrete request uses its selected implementation in the
    three-way policy query as well as in the instance graph. -/
namespace ViveProofs.Packages.Instances
open Vive.Core

/-- The two keys in Surface's provider index only prune impossible matches.
    A bare type parameter remains eligible for every receiver. -/
theorem receiver_index (pattern receiver : Ty) (bindings : List (String × Ty))
    (ok : pattern.receiverBindings? receiver = some bindings) :
    (TypeGrowth.isGround pattern → pattern = receiver) ∧
    ((∀ n, pattern ≠ Ty.var n) → pattern.headHash = receiver.headHash) := by
  rw [← Ty.receiverBindings?_matches ok]
  constructor
  · intro ground
    exact (TypeGrowth.ground ground).symm
  · intro bound
    cases pattern <;> first | exact False.elim (bound _ rfl) | simp only [Ty.subst,Ty.headHash]

def Ground (types : List Ty) := ∀ t ∈ types, TypeGrowth.isGround t

theorem Ground.subst (ok : Ground types) (bindings) : TypeBindings.substTuple types bindings = types :=
  (List.map_congr_left (fun t ht => TypeGrowth.ground (env := bindings) (ok t ht))).trans (List.map_id _)

theorem Ground.no_override (h : Ground types) (b : ProcedureBindings) (miss : b.targets.lookup types = none) :
    b.mayOverride types = false := by
  apply Bool.eq_false_iff.mpr
  intro over
  obtain ⟨pair,mem,bs,eq⟩ := TypeBindings.override_iff.mp over
  have absent := List.lookup_eq_none_iff.mp miss pair mem
  rw [h.subst bs] at eq
  simp [eq] at absent

private theorem Ground.family (h : Ground ts)
    (hit : ProcedureBindings.familyTarget? row ts = some (n,args)) : Ground args := by
  unfold ProcedureBindings.familyTarget? at hit
  split at hit
  · contradiction
  split at hit
  case h_2 => contradiction
  simp [guard] at hit
  simp only [Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,_,_,_,_,rfl⟩ := hit
  have nominal := h _ List.mem_cons_self
  unfold TypeGrowth.isGround at nominal
  rw [Ty.anyTerm] at nominal
  simpa [Ty.anyTerms_eq,Ground,TypeGrowth.isGround] using nominal

private def forwarded (r : CallRestrictions) (f : OpenCallEffects) (worker : ProcInstance) := Id.run do
  let some target := worker.fixedWorker? f.methods[worker.name]? | return .conditional
  return r.bodyEffect f target.name target.types

private theorem active {p : Checked} {r : CallRestrictions} (enabled : r.openEffects = some f)
    (stored : f.methods[req.name]? = p.methods.lookup req.name) (ground : Ground req.types)
    (advance : ∀ w, Ground w.types → ((MethodChoice.forward w).enter p.methods.target?).resolve req = .ok i →
      forwarded r f w = r.bodyEffect f i.name i.types)
    (select : p.selectMethod req = .ok i) :
    r.callEffect req.name req.types = r.bodyEffect f i.name i.types := by
  have selected := Resolution.requested select
  dsimp only [MethodTable.select,MethodTable.choice,MethodLookup.choice,MethodTable.direct] at selected
  unfold MethodTable.step ProcedureBindings.choose at selected
  simp only [CallRestrictions.callEffect,ProcedureBindings.choose,Id.run,enabled,stored]
  cases branch : p.methods.lookup req.name <;> simp only [branch] at selected
  · cases selected; rfl
  rename_i b
  cases target : b.targets.lookup req.types <;> simp only [target] at selected ⊢
  case some t => cases selected; rfl
  have fixed := ground.no_override b target
  have recv : b.fixedReceiver? req.types = b.receiverTarget? req.types := by
    simp [ProcedureBindings.fixedReceiver?,guard,fixed]
  rw [recv]
  cases receiver : b.receiverTarget? req.types <;> simp only [receiver] at selected ⊢
  case some t =>
    exact advance ⟨t,req.types.tail⟩ (fun u m => ground u (List.mem_of_mem_tail m)) selected
  cases default_ : b.hasDefault <;> simp only [default_,Bool.false_eq_true,if_false,if_true] at selected ⊢
  · cases family : b.familyTarget? req.types <;> simp only [family] at selected ⊢
    · cases selected
    · rename_i pair
      obtain ⟨n,args⟩ := pair
      exact advance ⟨n,args⟩ (ground.family family) selected
  · cases selected
    simp [fixed]

private theorem body_known {p : Checked} (issued : p.callRestrictions instances policy = .ok r)
    (member : i ∈ instances) :
    r.bodyEffect f i.name i.types = if r.contains i.name i.types then .excluded else .safe := by
  rw [CallRestrictions.bodyEffect,table_entry issued i,if_pos member]

private theorem filtered (m : MethodTable) (keep : String → Bool) (unique : (m.map Prod.fst).Nodup) (name : String) :
    (Std.HashMap.ofList (m.filter fun (n,_) => keep n))[name]? =
      if keep name then m.lookup name else none := by
  let rows := m.filter fun (n,_) => keep n
  have distinct : (rows.map Prod.fst).Nodup := List.Nodup.sublist (List.filter_sublist.map _) unique
  cases hit : (if keep name then m.lookup name else none) with
  | none =>
    apply Std.HashMap.getElem?_ofList_of_contains_eq_false
    apply Bool.eq_false_iff.mpr
    intro included
    obtain ⟨⟨n,b⟩,member,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp included)
    obtain ⟨stored,here⟩ := List.mem_filter.mp member
    have missing : m.lookup n = none := by simpa [show keep n = true from here] using hit
    have wrong := List.lookup_eq_none_iff.mp missing _ stored
    simp at wrong
  | some b =>
    apply Std.HashMap.getElem?_ofList_of_mem (k := name) (by simp)
    · simpa [List.Nodup,List.pairwise_map,rows] using distinct
    · split at hit
      · rename_i here
        exact List.mem_filter.mpr ⟨Resolution.lookup_mem hit,here⟩
      contradiction

/-- Choices omitted from the open restriction table cannot lead to an
    excluded worker, including at a second registered edge. -/
private theorem unindexed {req i : ProcInstance} {p : Checked} (issued : p.callRestrictions instances policy = .ok r)
    (routes : OpenCallEffects.Routes f p.methods r.blocked) (dependent : f.dependent.contains req.name = false)
    (first : CallPolicy.Methods.Dispatch p.methods req.name k)
    (second : i.name = k ∨ CallPolicy.Methods.Dispatch p.methods k i.name) :
    r.bodyEffect f req.name req.types = if r.contains i.name i.types then .excluded else .safe := by
  have source : req.name ∉ r.blocked := by
    intro denied
    have mem := routes.retained _ _ first denied
    simp [Std.HashSet.mem_iff_contains,dependent] at mem
  have next := ((Checked.restrictions_linked issued).2 _ source).2 _ first
  have target : i.name ∉ r.blocked := by
    rcases second with rfl | reg
    · exact next
    exact ((Checked.restrictions_linked issued).2 _ next).2 _ reg
  have fixed : f.intrinsic.contains req.name = false := Bool.eq_false_iff.mpr
    (fun h => source (routes.fixed _ (Std.HashSet.mem_iff_contains.mpr h)))
  have blocked : r.blocked.contains req.name = false := by simpa [Std.HashSet.mem_iff_contains] using source
  unfold CallRestrictions.bodyEffect
  rw [table_entry issued req,admits_instances issued source,admits_instances issued target]
  by_cases mem : req ∈ instances <;> simp [mem,dependent,fixed,blocked]

private theorem advance {p : Checked} (issued : p.callRestrictions instances policy = .ok r)
    (routes : OpenCallEffects.Routes f p.methods r.blocked) (unique : p.methods.Unique) (member : i ∈ instances)
    (w : ProcInstance) (ground : Ground w.types)
    (hit : ((MethodChoice.forward w).enter p.methods.target?).resolve req = .ok i) :
    forwarded r f w = r.bodyEffect f i.name i.types := by
  have indexed : f.methods[w.name]? = if f.dependent.contains w.name then p.methods.lookup w.name else none := by
    rw [routes.table]
    exact filtered p.methods _ unique w.name
  cases row : p.methods.lookup w.name
  · simp [MethodChoice.enter,MethodTable.target?,row] at hit
    subst i
    simp [forwarded,ProcInstance.fixedWorker?,guard,Id.run,indexed,row]
  rename_i b
  cases tuple : b.targets.lookup w.types <;> simp [MethodChoice.enter,MethodTable.target?,row,tuple] at hit
  · subst i
    cases dependent : f.dependent.contains w.name <;>
      simp [forwarded,ProcInstance.fixedWorker?,guard,Id.run,indexed,dependent,row,tuple,ground.no_override b tuple]
  rename_i n
  subst i
  cases dependent : f.dependent.contains w.name <;> simp [forwarded,ProcInstance.fixedWorker?,guard,Id.run,indexed,dependent,row,tuple]
  have first : CallPolicy.Methods.Dispatch p.methods w.name n :=
    ⟨b,Resolution.lookup_mem row,.inl ⟨_,Resolution.lookup_mem tuple⟩⟩
  exact (unindexed (i := ⟨n,[]⟩) issued routes dependent first (.inl rfl)).trans (body_known issued member).symm

/-- With a supplied destination and a ground request, dispatch agrees
    with its tuple decision. In particular, an unrelated implementation
    cannot turn a permitted concrete call into a conditional one. -/
theorem callEffect_selected {p : Checked} (unique : p.methods.Unique)
    (issued : p.callRestrictions instances policy = .ok r) (ground : Ground req.types)
    (select : p.selectMethod req = .ok i) (member : i ∈ instances) :
    r.callEffect req.name req.types = if r.contains i.name i.types then .excluded else .safe := by
  have routes := Checked.restrictions_routes issued
  unfold CallRestrictions.Routes at routes
  cases enabled : r.openEffects with
  | none =>
    rw [enabled] at routes
    rcases redirect select with same | reg
    · cases same; simp [Id.run,CallRestrictions.callEffect,enabled]
    exact (routes _ _ reg.choose_spec.1).elim
  | some f =>
    rw [enabled] at routes
    have indexed : f.methods[req.name]? = if f.dependent.contains req.name then p.methods.lookup req.name else none := by
      rw [routes.table]
      exact filtered p.methods _ unique req.name
    cases dependent : f.dependent.contains req.name with
    | true =>
      simp only [dependent,if_true] at indexed
      rw [active enabled indexed ground (advance issued routes unique member) select,body_known issued member]
    | false =>
      simp only [dependent,Bool.false_eq_true,if_false] at indexed
      have body : r.callEffect req.name req.types = r.bodyEffect f req.name req.types := by
        simp [Id.run,CallRestrictions.callEffect,enabled,indexed]
      rw [body]
      rcases redirect select with same | reg
      · cases same; exact body_known issued member
      obtain ⟨_,first,second⟩ := reg
      exact unindexed issued routes dependent first second

def Permits (p : Checked) (policy : CallPolicy) (i : ProcInstance) : Prop :=
  ∀ j, Needed p [i] j → ¬ Violation p p.procs policy j.name

theorem callEffect_safe_iff {p : Checked} (unique : p.methods.Unique)
    (chosen : p.instancesFrom roots = .ok instances) (issued : p.callRestrictions instances policy = .ok r)
    (ground : Ground req.types) (sel : p.selectMethod req = .ok i) (at_ : Needed p roots i) :
    r.callEffect req.name req.types = .safe ↔ Permits p policy i := by
  rw [callEffect_selected unique issued ground sel ((covers chosen).needed at_)]
  have denied := contains_needed_iff chosen at_ issued
  unfold Permits
  cases hit : r.contains i.name i.types <;> simp [hit] at denied ⊢
  all_goals exact denied

theorem external_iff {p : Checked} (issued : p.callRestrictions instances policy = .ok r)
    (active : policy != .noFault) (name : String) (types : List Ty) :
    r.external name types = false ↔
      ∀ t ∈ (policy.native p).arguments name types, ¬ CallPolicy.Storage.External p.records t := by
  have storage := (Checked.restrictions_graph issued).1
  change (r.nativeTypes.arguments name types).any (CallPolicy.nativeInput r.nativeTypes) = false ↔ _
  rw [storage]
  simp [←CallPolicy.Storage.native_iff active storage]

private theorem gate (verdict : EffectVerdict) (provider : Bool) :
    (verdict == .safe && !provider) = true ↔ verdict = .safe ∧ provider = false := by
  cases verdict <;> cases provider <;> simp <;> decide

/-- The worker permission guard for any ground call reached from the
    selected roots of a checked program. Source admission determines
    the method table, and the caller's operands determine the target. -/
theorem request_iff {p : Checked} (unique : p.methods.Unique) (chosen : p.instancesFrom roots = .ok instances)
    (issued : p.callRestrictions instances policy = .ok r) (active : policy != .noFault)
    (caller : Needed p roots src) (request : Requested p src req) (ground : Ground req.types) :
    ∃ i, p.selectMethod req = .ok i ∧
      ((r.callEffect req.name req.types == .safe && !r.external req.name req.types) = true ↔
        Permits p policy i ∧ ∀ t ∈ (policy.native p).arguments req.name req.types, ¬ CallPolicy.Storage.External p.records t) := by
  have ready := covers chosen
  obtain ⟨i,sel⟩ := (ready.resolved _ (ready.needed caller)).2 req request
  have next := Needed.call caller ⟨req,request,sel⟩
  exact ⟨i,sel,by rw [gate,callEffect_safe_iff unique chosen issued ground sel next,
    external_iff issued active]⟩

private theorem from_methods {p : Checked} (discovered : p.methodInstances ordinary = .ok instances)
    (at_ : src ∈ instances) : ∃ roots, p.instancesFrom roots = .ok instances ∧ Needed p roots src := by
  unfold Checked.methodInstances at discovered
  split at discovered
  · cases discovered; cases at_
  simp only [pure_bind] at discovered
  have got := indexed_iff.mpr discovered
  exact ⟨_,got,((instances_exact got).2 _).mp at_⟩

/-- The method inventory issued by ordinary source admission supplies
    the concrete closure and a unique method table. -/
theorem checked_request_iff (accepted : check program = .ok p) (discovered : p.methodInstances ordinary = .ok instances)
    (issued : p.callRestrictions instances policy = .ok r) (active : policy != .noFault)
    (member : src ∈ instances) (request : Requested p src req) (ground : Ground req.types) :
    ∃ i, p.selectMethod req = .ok i ∧
      ((r.callEffect req.name req.types == .safe && !r.external req.name req.types) = true ↔
        Permits p policy i ∧ ∀ t ∈ (policy.native p).arguments req.name req.types, ¬ CallPolicy.Storage.External p.records t) := by
  obtain ⟨_,chosen,at_⟩ := from_methods discovered member
  exact request_iff (check_methodNames accepted) chosen issued active at_ request ground

end ViveProofs.Packages.Instances
