-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Values
import ViveProofs.Cost.Specialization.Dispatch

/-! An instance inherits a literal or a constructor application from
    a predecessor of each parameter. Missing arguments leave a free
    variable, and exact redirects initialize the empty tuple. -/
namespace ViveProofs.Cost.Specialization.Origins

open Vive.Core Vive.Core.TypeGrowth
open Typing.Nominals (terms)
open TypeBindings (Env)
open Values (Cell memo)

abbrev Site := String × Call

def requests (p : Checked) : List Site := unique (p.procs.flatMap fun q =>
  (q.callSites.toOption.getD []).map (q.decl.name,·))

theorem present {p : Checked} (seen : q ∈ p.procs) (read_ : CheckedProc.callSites q = .ok cs) (m : c ∈ cs) :
    (q.decl.name,c) ∈ requests p := by
  simp only [requests,member]
  exact List.mem_flatMap.mpr ⟨q,seen,List.mem_map_of_mem (by simpa [read_,Except.toOption] using m)⟩

def params (p : Checked) (name : String) := ((p.findProc? name).map (·.decl.params)).getD []

theorem params_eq {p : Checked} (hit : p.findProc? n = some q) : params p n = q.decl.params := by
  unfold params; rw [hit]; rfl

def bindings (p : Checked) (x : ProcInstance) := (params p x.name).zip x.types

def keys (p : Checked) : List Vertex := unique ((requests p).flatMap fun (caller,site) =>
  (names site.2).map (caller,·))

def ancestors (es : List Edge) (k : Vertex) :=
  (dependents (es.map (fun e => (e.src,e.dst))) [k]).toOption.getD []

theorem ancestor_iff : j ∈ ancestors es k ↔ Typing.Nominals.Path es j k := by
  obtain ⟨xs,found,holds⟩ := Typing.Nominals.reaches es k
  change dependents (es.map (fun e => (e.src,e.dst))) [k] = .ok xs at found
  simpa [ancestors,found,Except.toOption] using holds j

private theorem trans (prior : Typing.Nominals.Path es i j) (next : Typing.Nominals.Path es j k) :
    Typing.Nominals.Path es i k := by
  induction prior with
  | refl => exact next
  | link m _ ih => exact .link m (ih next)

theorem upstream (link_ : e ∈ es) : ancestors es e.src ⊆ ancestors es e.dst :=
  fun _ h => ancestor_iff.mpr (trans (ancestor_iff.mp h) (.link link_ .refl))

structure Provider where
  owner : String
  from? : Option String
  args : Env

def initial (p : Checked) (x : ProcInstance) : Provider := ⟨x.name,none,bindings p x⟩
def caller (p : Checked) (who : String) (c : Call) : Provider := ⟨c.1,some who,(params p c.1).zip c.2⟩

def providers (p : Checked) (roots : List ProcInstance) :=
  (roots ++ exacts p).map (initial p) ++
  (requests p).flatMap fun (from_,site) => (recipes p site).map (caller p from_)

inductive Supply where
| literal (t : Ty)
| pattern (source : String) (t : Ty)

def Provider.offer (q : Provider) (param : String) :=
  match q.from?, q.args.lookup param with
  | some n, some ty => Supply.pattern n ty
  | _,_ => Supply.literal ((Ty.var param).subst q.args)

def atKey (items : List Provider) (key : Vertex) :=
  (items.filter (·.owner == key.1)).map fun q => q.offer key.2

def Supply.literals : Supply → List Ty
| .literal t => terms t
| .pattern _ t => (terms t).filter isGround

def Supply.forms : Supply → List (String × Ty)
| .literal _ => []
| .pattern n t => ((terms t).filter expanding).map (n,·)

def cell (claims : List Supply) : Cell := ⟨unique (claims.flatMap Supply.literals),unique (claims.flatMap Supply.forms)⟩

private theorem flattened {xs ys : List α} {f : α → List β} (le : xs ⊆ ys) : xs.flatMap f ⊆ ys.flatMap f := by
  intro t m
  obtain ⟨x,h,mem⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨x,le h,mem⟩

private theorem carried {h : List Supply} (le : h ⊆ g) : (cell h).le (cell g) := by
  constructor <;> intro t m <;> simp only [cell,member] at m ⊢ <;> exact flattened le m

theorem literals (offered : Supply.literal t ∈ claims) : terms t ⊆ (cell claims).literals := by
  intro u m; simp only [cell,member]
  exact List.mem_flatMap.mpr ⟨_,offered,m⟩

theorem captures (offered : Supply.pattern src t ∈ claims) : Values.Captures (cell claims) src t := by
  constructor <;> intro u m yes <;> simp only [cell,member]
  · exact List.mem_flatMap.mpr ⟨_,offered,List.mem_filter.mpr ⟨m,yes⟩⟩
  exact List.mem_flatMap.mpr ⟨_,offered,List.mem_map_of_mem (List.mem_filter.mpr ⟨m,yes⟩)⟩

def offers (p : Checked) (roots : List ProcInstance) (es : List Edge) (k : Vertex) :=
  (ancestors es k).flatMap (atKey (providers p roots))

def rules (p : Checked) (roots : List ProcInstance) (es : List Edge) : Values.Table Cell :=
  let ks := keys p
  let here := memo ks (atKey (providers p roots))
  memo ks fun k => cell ((ancestors es k).flatMap here)

@[simp] theorem rules_at : rules p roots es k = cell (offers p roots es k) := by simp [rules,offers]

theorem flows (p roots es) : Values.Flows (rules p roots es) es := by
  intro e m
  simp only [rules_at]
  exact carried (flattened (upstream m))

theorem offered (m : q ∈ providers p roots) : Provider.offer q n ∈ offers p roots es (q.owner,n) :=
  List.mem_flatMap.mpr ⟨_,ancestor_iff.mpr .refl,List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp⟩)⟩

def Inside (p : Checked) (roots : List ProcInstance) (es : List Edge) (x : ProcInstance) :=
  Values.Resides (rules p roots es) es x.name (bindings p x)

private theorem first (m : i ∈ roots ++ exacts p) : Inside p roots es i := by
  have mem : initial p i ∈ providers p roots := List.mem_append_left _ (List.mem_map_of_mem m)
  intro n t h
  have slot : Supply.literal ((Ty.var n).subst (bindings p i)) ∈ offers p roots es (i.name,n) := offered mem
  exact Values.seeded (by rw [rules_at]; exact literals slot h)

private theorem passed {p : Checked} {dst : ProcInstance} {raw : Call} (growth : Vive.Core.TypeGrowth.check es = .ok ()) (before : Inside p roots es x)
    (request : (x.name,raw) ∈ requests p) (selected : (dst.name,ts) ∈ recipes p raw)
    (links : Supplies es x.name dst.name (params p dst.name) ts)
    (project : Projection (bindings p x) ts dst.types) : Inside p roots es dst := by
  have key : caller p x.name (dst.name,ts) ∈ providers p roots :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,request,List.mem_map_of_mem selected⟩)
  intro n value used
  have item : _ ∈ offers p roots es (dst.name,n) := offered (n := n) key
  have read_ := project.lookup (params p dst.name) n
  change value ∈ terms ((Ty.var n).subst ((params p dst.name).zip dst.types)) at used
  cases h : ((params p dst.name).zip ts).lookup n with
  | none =>
    simp only [h] at read_
    rw [read_] at used
    have literal : Supply.literal (.var n) ∈ offers p roots es (dst.name,n) := by
      simpa [Provider.offer,caller,h,Ty.subst] using item
    exact Values.seeded (by rw [rules_at]; exact literals literal used)
  | some t =>
    simp only [h] at read_
    have part := Typing.Nominals.nested read_ used
    have known : Supply.pattern x.name t ∈ offers p roots es (dst.name,n) := by simpa [Provider.offer,caller,h] using item
    exact Values.formed growth (flows p roots es) before (by rw [rules_at]; exact captures known)
      (Values.delivered links h) (Typing.Nominals.self t) part

def seeds (p : Checked) (roots : List ProcInstance) := depths ((roots ++ exacts p).flatMap ProcInstance.types)

def templateHeight (p : Checked) :=
  depths ((requests p).flatMap fun (_,c) => (recipes p c).flatMap Prod.snd)

def height (p : Checked) (roots : List ProcInstance) (es : List Edge) :=
  limit (seeds p roots) (templateHeight p) ((stages es).length+1)

structure Holds (p : Checked) (roots : List ProcInstance) (es : List Edge) (x : ProcInstance) : Prop where
  types : Inside p roots es x
  fits : Fits (seeds p roots) (templateHeight p) (stage es) x.name (bindings p x)
  depth : depths x.types ≤ height p roots es

theorem root (m : i ∈ roots ++ exacts p) : Holds p roots es i := by
  have room n : depths i.types ≤ limit (seeds p roots) (templateHeight p) n := by
    have le : depths i.types ≤ seeds p roots := depths_le.mpr fun t h =>
      depths_le.mp (Nat.le_refl _) _ (List.mem_flatMap.mpr ⟨_,m,h⟩)
    exact Nat.le_trans le (Nat.le_add_right ..)
  refine ⟨first m,fun n => ?_,room _⟩
  rw [Ty.subst]
  cases e : (bindings p i).lookup n
  · simp [depth]
  · exact depths_le.mp (room _) _ (List.of_mem_zip (Packages.Resolution.lookup_mem e)).2

theorem forwarded {p : Checked} {dst : ProcInstance} {raw : Call} (growth : Vive.Core.TypeGrowth.check es = .ok ())
    (before : Holds p roots es x) (request : (x.name,raw) ∈ requests p) (selected : (dst.name,ts) ∈ recipes p raw)
    (links : Supplies es x.name dst.name (params p dst.name) ts)
    (project : Projection (bindings p x) ts dst.types) : Holds p roots es dst := by
  have width : depths ts ≤ templateHeight p := depths_le.mpr fun _ h =>
    depths_le.mp (Nat.le_refl _) _ (List.mem_flatMap.mpr ⟨_,request,List.mem_flatMap.mpr ⟨_,selected,h⟩⟩)
  refine ⟨passed growth before.types request selected links project,fun n => ?_,
    Nat.le_trans project.size (site_height (stage_le _) before.fits width)⟩
  rw [Ty.subst]
  cases read_ : (bindings p dst).lookup n
  · simp [depth]
  obtain ⟨pat,slot,part⟩ := project.position read_
  have spec : Constrained (stage es) x.name dst.name n pat := fun _ _ h =>
    stage_supports growth (links (emits slot h))
  exact Nat.le_trans (sub_depth part) (argument _ _ before.fits (depths_le.mp width _ (List.of_mem_zip slot).1) spec)

theorem held {p : Checked} (legal : GroundKeys p.methods) (growth : finiteNativeInstantiations p = .ok ())
    (wanted : Packages.Instances.Needed p roots x) : Holds p roots (nativeGraph p) x := by
  obtain ⟨read_,ran⟩ := extracted growth
  induction wanted with
  | root m => exact root (List.mem_append_left _ m)
  | @call src dst _ edge ih =>
    obtain ⟨_,⟨q,get,n,ts,invoked,rfl⟩,selected⟩ := edge
    have trace := describes legal selected
    rcases trace with literal | ⟨⟨target,args⟩,m,eq,projection⟩
    · exact root (List.mem_append_right _ literal)
    cases eq
    obtain ⟨owner_,who⟩ := owner get
    obtain ⟨cs,read,all⟩ := collected read_ q owner_
    have site := (CheckedProc.callSites_iff read).mpr invoked
    have request := present owner_ read site
    obtain ⟨target,found,arcs⟩ := all _ site _ m
    rw [who] at arcs request
    refine forwarded ran ih request m ?_ ?_
    · rwa [params_eq found]
    · rwa [bindings,params_eq get]

end ViveProofs.Cost.Specialization.Origins
