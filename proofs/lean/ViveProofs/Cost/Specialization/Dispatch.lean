-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Native
import Vive.Core.TypeGrowth.Terms
import Vive.Core.TypeBindingsProof
import ViveProofs.Packages.Resolution.Winner

/-! Dispatch tables installed by source bindings have closed exact keys
    and receiver policies. An actual redirect agrees with the source
    template collected by the growth check, including receiver fixing
    and projection of a constructor's type arguments. -/
namespace ViveProofs.Cost.Specialization

open Vive.Core Vive.Core.TypeGrowth ViveProofs.Packages.Resolution
open ViveProofs.Packages.Resolution renaming get → bindingsFor

private theorem no_vars (h : Typing.Formed lookup [] slot t) (w) : Vive.Core.TypeGrowth.variables t w = [] := by
  induction h generalizing w <;> simp_all [Vive.Core.TypeGrowth.variables,List.flatMap_eq_nil_iff]

theorem formed_ground (h : Typing.Formed lookup [] slot t) : isGround t :=
  (ground_iff t false).mpr (no_vars h false)

def Literal : Binding → Prop
  | .tuple ts _ => ∀ t ∈ ts, isGround t
  | .receiver t _ => isGround t
  | .family .. => True

def GroundKeys (table : MethodTable) := ∀ n b, Stored (bindingsFor table n) b → Literal b

theorem authorized (h : Authorizes records scope binding n item m d) : Literal item := by
  have valid := h.frame.formed
  unfold ValidTypes at valid
  cases h.entry with
  | tuple _ nil => rw [nil] at valid; exact fun t m => formed_ground (valid t m)
  | receiver _ nil shape => rw [nil,shape] at valid; exact formed_ground (valid _ List.mem_cons_self)
  | family => trivial

private theorem renamed (ok : Literal b) (f) : Literal (b.rename f) := by cases b <;> exact ok

theorem keys (h : Provenance p [] b) : GroundKeys b.methods := by
  intro n item read_
  have here : Published b.methods n item := stored_in (by cases item <;> exact lookup_mem read_)
  obtain ⟨_,i,src | imp,_,rfl⟩ := (h.choices .nil).mp here
  · obtain ⟨_,_,_,_,e⟩ := src
    exact renamed (authorized e) _
  · simp [Published] at imp

theorem source_keys (done : Vive.Core.check p = .ok out) : GroundKeys out.methods := by
  obtain ⟨b,provenance,eq⟩ := ViveProofs.Packages.Resolution.checked done
  rw [eq]
  exact keys provenance

theorem rechecked_keys {img : KeyLower.ConcreteImage} (done : img.recheck = .ok out) : GroundKeys out.methods := by
  obtain ⟨_,read_,rfl⟩ := img.recheck_prepared done
  obtain ⟨b,_,provenance,_,_,eq⟩ := prepared read_
  rw [eq]
  exact keys provenance

theorem package_keys {graph : Checked} (auth : Grounded inputs images) (linked_ : Vive.Compiler.Package.link images = .ok graph) :
    GroundKeys graph.methods := by
  intro n item read_
  obtain ⟨img,_,trace⟩ := (auth.linked linked_).mp read_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,f,proof,_,rfl⟩ := trace.origin
  exact renamed (authorized proof) f

private def again (env bs : TypeBindings.Env) := bs.map fun (n,t) => (n,t.subst env)

private theorem repeated (env bs : TypeBindings.Env) (n : String) :
    (again env bs).lookup n = (bs.lookup n).map (·.subst env) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    cases same : n == k <;> simp only [again,List.map_cons,List.lookup,same]
    · exact ih
    · rfl

private theorem twice (env) (t : Ty) : t.subst (again env env) = (t.subst env).subst env := by
  induction t using Ty.rec (motive_2 := fun ts =>
    ts.map (·.subst (again env env)) = (ts.map (·.subst env)).map (·.subst env))
  case var n =>
    simp only [Ty.subst,repeated]
    cases h : env.lookup n <;> simp [Ty.subst,h]
  all_goals simp_all [Ty.subst]

private theorem agrees (hit : Ty.receiverBindings? source policy = some fixed) (ok : source.subst env = policy) :
    TypeBindings.Agrees env fixed := by
  obtain ⟨xs,ran,_,same,_⟩ := TypeBindings.complete ok (.empty _)
  have there := (Option.filter_eq_some.mp hit).1
  rw [ran] at there
  cases Option.some.inj there
  exact same

/-- Applying the environment twice is also a solution for a ground
    receiver. Every binding forced by matching that receiver therefore
    has the same value after another substitution. -/
theorem fixed_args (hit : Ty.receiverBindings? source policy = some fixed) (ok : source.subst env = policy)
    (closed : isGround policy) (t : Ty) : (t.subst fixed).subst env = t.subst env := by
  have one := agrees hit ok
  have twice_ : source.subst (again env env) = policy := by rw [twice,ok,ground closed]
  have both := agrees hit twice_
  refine Ty.subst_fixed_args t fixed env (fun n v found => ?_)
  have same := one n v found
  have full := both n v found
  rw [twice,same] at full
  exact full.trans same.symm

private def enabled (row : ProcedureBindings) := !row.receivers.isEmpty || !row.families.isEmpty

private theorem kept {rows : MethodTable} (has : enabled (bindingsFor rows name)) :
    (rows.filter (fun pair => enabled pair.2)).lookup name = some (bindingsFor rows name) := by
  induction rows with
  | nil => simp [bindingsFor,enabled] at has
  | cons x xs ih =>
    obtain ⟨k,r⟩ := x
    cases first : name == k
    · cases ok : enabled r <;> simp [bindingsFor,List.lookup,first,ok] at has ⊢ <;> exact ih has
    · have yes : enabled r := by simpa [bindingsFor,List.lookup,first] using has
      simp [bindingsFor,List.lookup,first,yes]

private theorem retained {p : Checked} (used : (bindingsFor p.methods n).receivers ≠ [] ∨ (bindingsFor p.methods n).families ≠ []) :
    (routes p).lookup n = some (bindingsFor p.methods n) := by
  refine kept ?_
  simpa [enabled] using used

private theorem exact_tuple {t : MethodTable} (hit : (bindingsFor t n).targets.lookup ts = some dest) :
    t.select ⟨n,ts⟩ = .ok ⟨dest,[]⟩ := by
  cases row : t.lookup n <;> simp [bindingsFor,row] at hit
  simp only [MethodTable.select,MethodTable.choice,MethodLookup.choice,MethodTable.direct,MethodTable.step,ProcedureBindings.choose,row,hit]
  rfl

def exacts (p : Checked) : List ProcInstance :=
  p.methods.flatMap fun (_,row) => row.targets.map fun (_,name) => ⟨name,[]⟩

theorem literal_member {p : Checked} (hit : (bindingsFor p.methods n).targets.lookup ts = some name) :
    (⟨name,[]⟩ : ProcInstance) ∈ exacts p := by
  obtain ⟨row,m,k⟩ := stored_in (i := .tuple ts name) (lookup_mem hit)
  exact List.mem_flatMap.mpr ⟨_,m,List.mem_map_of_mem k⟩

theorem exacts_empty (hit : i ∈ exacts p) : i.types = [] := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem unblocked {p : Checked} (keys : GroundKeys p.methods)
    (selected : p.methods.select (ProcInstance.ofCall n ts env) = .ok dest) (more : dest ∉ exacts p) :
    (bindingsFor p.methods n).targets.lookup ts = none := by
  cases hit : (bindingsFor p.methods n).targets.lookup ts with
  | none => rfl
  | some name =>
    have closed := keys n (.tuple ts name) hit
    have eq : ts.map (·.subst env) = ts := by
      calc
        _ = ts.map id := List.map_congr_left (fun t m => ground (closed t m))
        _ = ts := by simp
    simp only [ProcInstance.ofCall,eq,exact_tuple hit] at selected
    cases Except.ok.inj selected
    exact (more (literal_member hit)).elim

private theorem offers {p : Checked} (keys : GroundKeys p.methods)
    (picked : p.methods.select (ProcInstance.ofCall key (s::ts) env) = .ok dest) (more : dest ∉ exacts p)
    (used : (bindingsFor p.methods key).receivers ≠ [] ∨ (bindingsFor p.methods key).families ≠ []) :
    alternatives (routes p) (key,s::ts) =
      (bindingsFor p.methods key).families.map (family s) ++ (bindingsFor p.methods key).receivers.filterMap (receiver s ts) := by
  simp [alternatives,retained used,unblocked keys picked more]

theorem family_projects {s : Ty} {impl : InterfaceImpl} (matches_ : s.subst env = .named n args)
    (arity : args.length = impl.params.length) : Projection env (family s (n,impl)).2 args := by
  cases s <;> simp only [Ty.subst] at matches_ <;> try contradiction
  case named k ts =>
    obtain ⟨rfl,rfl⟩ := Ty.named.inj matches_
    simpa [family] using Projection.apply_ ts env
  case var x =>
    have shape : (Ty.var x).subst env = .named n args := by simpa [Ty.subst] using matches_
    have parts_ : args ⊆ Typing.Nominals.terms ((Ty.var x).subst env) := by
      rw [shape]
      exact fun _ m => component m
    simpa [family,arity] using Projection.projected parts_

def Describes (p : Checked) (c : Call) (env : TypeBindings.Env) (dst : ProcInstance) :=
  dst ∈ exacts p ∨ ∃ option_ ∈ recipes p c, option_.1 = dst.name ∧ Projection env option_.2 dst.types

private theorem alternative {p : Checked} (keys : GroundKeys p.methods)
    (picked : p.methods.select (ProcInstance.ofCall n ts env) = .ok dst)
    (supplied : ts.map (·.subst env) = actual) (use_ : Stored (bindingsFor p.methods n) item)
    (method : Selects item actual dst) (more : dst ∉ exacts p) : Describes p (n,ts) env dst := by
  cases method with
  | tuple => exact .inl (literal_member use_)
  | @family key impl args arity =>
    obtain ⟨s,rest,rfl,match_,_⟩ := List.map_eq_cons_iff.mp supplied
    have m : (key,impl) ∈ (bindingsFor p.methods n).families := lookup_mem use_
    have all := offers keys picked more (.inr (List.ne_nil_of_mem m))
    refine .inr ⟨family s (key,impl),List.mem_cons_of_mem _ ?_,rfl,family_projects match_ arity⟩
    rw [all]
    exact List.mem_append_left _ (List.mem_map_of_mem m)
  | @receiver policy dest args =>
    obtain ⟨s,rest,rfl,match_,eq⟩ := List.map_eq_cons_iff.mp supplied
    obtain ⟨bs,fixed⟩ := TypeBindings.receiver_complete match_
    have m : (policy,dest) ∈ (bindingsFor p.methods n).receivers := lookup_mem use_
    have all := offers keys picked more (.inl (List.ne_nil_of_mem m))
    let patterns := rest.map (·.subst bs)
    have closed := keys n (.receiver policy dest) use_
    have exact_ : patterns.map (·.subst env) = args := by
      unfold patterns
      rw [List.map_map,←eq]
      exact List.map_congr_left (fun t _ => fixed_args fixed match_ closed t)
    refine .inr ⟨(dest,patterns),List.mem_cons_of_mem _ ?_,rfl,?_⟩
    · rw [all]
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,m,by simp [receiver,fixed,patterns]⟩)
    rw [←exact_]
    exact Projection.apply_ _ _

/-- Every nonempty selected argument tuple projects from one concrete
    recipe of the native growth checker. Exact overrides take no arguments. -/
theorem describes {p : Checked} (keys : GroundKeys p.methods) (picked : p.selectMethod (ProcInstance.ofCall n ts env) = .ok dst) :
    Describes p (n,ts) env dst := by
  by_cases empty : dst ∈ exacts p
  · exact .inl empty
  have method := requested picked
  rcases chosen method with rfl | route
  · exact .inr ⟨_,List.mem_cons_self,rfl,Projection.apply_ _ _⟩
  cases route with
  | direct stored sel => exact alternative keys method rfl stored sel empty
  | through _ _ tuple => exact .inl (literal_member tuple)

end ViveProofs.Cost.Specialization
