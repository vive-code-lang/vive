-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Selected
import ViveProofs.Packages.Resolution.Roles.Table
import ViveProofs.Typing.Producer.SafetySharing
import ViveProofs.Typing.Producer.SafetyRights

/-! Assemble declaration, permission and sharing evidence from the
    admission unit whose checked workers survived root selection. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Reference.Typed (Monomorphic)
open KeyLower

namespace IssuedProjection

structure Source (p : Checked) : Prop where
  layout : Typing.Nominals.Admitted p.records
  records : ViveProofs.Typing.Nominals p.records
  interfaces : ∀ plan q, q ∈ p.procs → Interface p plan q
  inputs : SharedProjection.Available p
  rights : PermissionProjection.Certified p

theorem checked (ok : Vive.Core.check raw = .ok p) (plain : Admission.Ordinary p)
    (ext : Requirements.External p) : Source p := by
  exact ⟨check_nominals ok,admitted_nominal ok,fun _ _ m => check_interface ok m _,SharedProjection.checked ok plain,
    PermissionProjection.checked ok plain ext⟩

structure Suppliers (p : Checked) : Prop where
  metadata : Requirements.External p
  unlinked : ∀ q ∈ p.procs, ∀ w, q.decl.nativeLeaf ≠ some (.linked w)

theorem rechecked (library : Templates.Library) (accepted : Vive.Core.check raw = .ok p)
    (loaded : ConcreteImage.build p name all wanted = .ok image) (again : image.recheck = .ok r)
    (methods : r.methods = []) (ext : Suppliers r) : Source r := by
  obtain ⟨sig,mono⟩ := Images.fromSource accepted loaded (.inr library) again
  have plain : Admission.Ordinary r := ⟨methods,Signature.logical (fun q m => sig q m (CallFrame.infer r)) mono⟩
  exact ⟨image.recheck_nominals again,rechecked_nominal again,fun _ _ m => recheck_interface again m (sig _ m _),
    SharedProjection.rechecked again plain ext.unlinked,
    PermissionProjection.rechecked again plain ext.metadata (Protocol.imageGrants loaded again) sig⟩

private def ReturnsLive (q : CheckedProc) :=
  ∀ i ∈ q.decl.requiredReadOnly, Found q.decl.args[i]? fun s => s.live

private def BoundCallbacks (g : Checked) :=
  ∀ q ∈ g.procs, ∀ name ts, q.decl.callback = some (name,ts) → ∃ b, g.findProc? name = some b

private theorem bound_callbacks (known : Packages.WorkerLookup.Exact g) (cb : Requirements.Callbacks g)
    (plain : g.methods = []) (workers : Packages.Instances.Workers g roots) : BoundCallbacks g := by
  intro q mem name ts seen
  have call : q.Invokes name ts := .inr ⟨cb q mem (by simp [seen]),seen⟩
  exact Packages.Preparation.retained_call workers (known q mem) call (by rw [plain]; rfl)

private theorem kept_callbacks {unit : Admission.Prepared} (src : Vive.Core.check raw = .ok unit.checked)
    (stage : Admission.Safety unit s supplied_) (keep : sourceGraph? unit.checked all = .ok (some g))
    (known : Packages.WorkerLookup.Exact g) (cb : Requirements.Callbacks g) (workers : Packages.Instances.Workers g roots) :
    BoundCallbacks g := by
  have eq := (SafetyAgreement.methods stage).trans (selection_reused keep).methods.symm
  have chooses := (SafetyAgreement.routes src stage keep).selects
  intro q mem name ts seen
  have zero := SafetyAgreement.callback keep mem seen
  subst ts
  have call : q.Invokes name [] := .inr ⟨cb q mem (by simp [seen]),seen⟩
  obtain ⟨_,dst,child,sel,found⟩ := Packages.Preparation.invocation workers (known q mem) call
  have same := Packages.Resolution.requested (chooses _ mem _ call)
  rw [eq] at same
  have picked := Packages.Resolution.requested sel
  change g.methods.select (SafetyAgreement.mono name) = .ok dst at picked
  rw [Except.ok.inj (picked.symm.trans same)] at found
  exact ⟨child,found⟩

private theorem interfaces (old : ∀ plan q, q ∈ p.procs → Interface p plan q) (retain : Selection p g)
    (types : Images.Signatures g) (bound : BoundCallbacks g) :
    ∀ plan q, q ∈ g.procs → Interface g plan q := by
  intro plan q mem
  obtain ⟨a,src,same⟩ := retain.worker q mem
  obtain ⟨_,lives,callback,shape⟩ := old plan a (findDecl?_member src).1
  refine ⟨types q mem plan,(congrArg ReturnsLive same).mp lives,?_,(congrArg CodeShape same).mp shape⟩
  rintro ⟨name,ts⟩ hit
  have seen : q.decl.callback = some (name,ts) := Option.mem_toList.mp hit
  have contract := congrArg (fun q : CheckedProc => q.decl.callback) same
  change a.decl.callback = q.decl.callback at contract
  obtain ⟨child,found⟩ := bound q mem name ts seen
  obtain ⟨cm,cn⟩ := findDecl?_member found
  obtain ⟨orig,used,eq⟩ := retain.worker child cm
  rw [cn] at used
  rw [←contract] at hit
  obtain ⟨target,read_,width⟩ := callback (name,ts) hit
  have here : (env p a.decl plan).callee name = some orig.decl := by
    change (p.findProc? name).map CheckedProc.decl = some orig.decl
    rw [used]
    rfl
  have size := congrArg (fun q : CheckedProc => q.decl.params) eq
  change orig.decl.params = child.decl.params at size
  have got : (env g q.decl plan).callee name = some child.decl := by
    change (g.findProc? name).map CheckedProc.decl = some child.decl
    rw [found]
    rfl
  have eq := Option.some.inj (read_.symm.trans here)
  change ts.length = target.params.length at width
  rw [eq,size] at width
  exact ⟨child.decl,got,width⟩

structure Ready (p : Checked) (names : List String) : Prop where
  layout : Typing.Nominals.Admitted p.records
  records : ViveProofs.Typing.Nominals p.records
  interfaces : ∀ plan q, q ∈ p.procs → Interface p plan q
  shares : ∀ n : Notes, Requirements.Visits p n → Contracts.Shares p n.active (activeInputs p n)
  rights : PermissionProjection.Chosen p names

theorem Source.project (src : Source p) (pick : Selection p g) (paths : Capabilities.Projection p g)
    (targets : Packages.Preparation.Targets g) (known : Packages.WorkerLookup.Exact g)
    (mono : Monomorphic g) (typed : Images.Signatures g) (cb : Requirements.Callbacks g) (plain : g.methods = [])
    (workers : Packages.Instances.Workers g roots) (reported : g.faultingProcs = .ok names) :
    Ready g names := by
  have faces := IssuedProjection.interfaces src.interfaces pick typed (bound_callbacks known cb plain workers)
  refine ⟨pick.records.symm ▸ src.layout,pick.records.symm ▸ src.records,faces,?_,(src.rights.selected paths pick targets reported).chosen⟩
  exact fun _ vis => src.inputs.selected pick mono targets known (fun b m => (faces (CallFrame.infer g) b m).2.2.2) vis

private theorem project_pruned (done : Pruned p g) (unique : (p.procs.map (·.decl.name)).Nodup) : Capabilities.Projection p g := by
  intro q mem
  obtain ⟨a,m,same⟩ := done.worker mem
  have name := congrArg (fun x : CheckedProc => x.decl.name) same.unhide
  change q.decl.name = a.decl.name at name
  exact ⟨a,name.symm ▸ findDecl?_named unique m,same⟩

/-- Untrusted flags on external declarations are properties of the original
    supplier and of the concrete declarations rebuilt from its headers. -/
structure Inputs (p : Checked) : Prop where
  initial : Requirements.External p
  roles : Packages.Resolution.Roles.CheckedForms p
  rebuilt : ∀ name all wanted image g, ConcreteImage.build p name all wanted = .ok image → image.recheck = .ok g → Suppliers g



theorem reused (src : Vive.Core.check raw = .ok p) (ext : Requirements.External p)
    (keep : sourceGraph? p all = .ok (some g)) (targets : Packages.Preparation.Targets g) (known : Packages.WorkerLookup.Exact g)
    (sig : Images.Signatures g) (cb : Requirements.Callbacks g) (workers : Packages.Instances.Workers g roots) :
    Ready g names := by
  obtain ⟨unit,rfl,s,visits,stage,infer_,scan,includes⟩ := SafetyAgreement.admission src
  have pick := selection_reused keep
  have bound := kept_callbacks src stage keep known cb workers
  have faces := interfaces (fun _ _ m => check_interface src m _) pick sig bound
  have claims := SafetyAgreement.rights (names:=names) src stage keep targets cb ext includes infer_
  exact ⟨pick.records.symm ▸ check_nominals src,pick.records.symm ▸ admitted_nominal src,faces,
    fun _ seen => SafetyAgreement.sharing src stage keep targets seen scan,claims⟩

theorem selected (library : Templates.Library) (accepted : Vive.Core.check raw = .ok p) (inputs : Inputs p)
    (run : p.specializeRoots roots = .ok (g,named))
    (cb : Requirements.Callbacks g) (reported : g.faultingProcs = .ok names)
    (mem : q ∈ g.procs) : Ready g names := by
  have known := Packages.WorkerLookup.specialized run
  have targets := Packages.Preparation.targets run
  obtain ⟨sig,mono⟩ := Images.specialized library accepted run
  have workers := (Packages.Instances.native run).workers
  rcases Images.paths run with absent | ⟨all,unnumbered,keep⟩ | ⟨key,all,wanted,image,r,made,again,cut⟩
  · simp [absent] at mem
  · exact reused accepted inputs.initial keep targets known sig cb workers
  have distinct := image.recheck_unique again
  have pick := selection_pruned distinct cut
  have fresh := inputs.rebuilt _ _ _ _ _ made again
  have plain := Packages.Resolution.Roles.recheck inputs.roles (.inr library) made again
  have methods := pick.methods.trans plain
  have src := rechecked library accepted made again plain fresh
  exact src.project pick (project_pruned cut distinct) targets known mono sig cb methods workers reported

abbrev Typed (g : Checked) (root : String) := (∃ n, WellTyped g root n) ∧ (certify g root).isOk

theorem Ready.certified (r : Ready g names) (known : Packages.WorkerLookup.Exact g)
    (unique : (g.procs.map (·.decl.name)).Nodup) (reported : g.faultingProcs = .ok names)
    (supplied : Protocol.Granted g (.ofList names)) (cb : Protocol.Callback.Recorded g)
    (source : ∀ b ∈ g.procs, body b → WorkerSource g b)
    (entry : g.findProc? root = some q) (impl : body q) : Typed g root := by
  let plan := CallFrame.infer g
  have types : Images.Signatures g := fun b m use => (r.interfaces use b m).1
  have bodies : Bodies g plan := by
    intro b m code
    exact (source b m code).recognized
      ⟨FramePolicy.inferred g b,.inr (.inr ⟨types b m plan,r.records.fields⟩),r.rights.positions r.layout types m code⟩
  obtain ⟨table,ctx⟩ := bodies.contexts
  let seed : Notes := {plan,frames := table}
  obtain ⟨s,run⟩ := Faults.terminates g seed
  let n := {seed with faulty := s}
  have see := Protocol.visits (n:=n) ctx known
  have chosen : Faults.collect g n = .ok n.faulty := run
  obtain ⟨policy,least⟩ := Faults.collected chosen
  have sub := least _ (Requirements.named_policy reported see cb.providers.calls (cb.visible n))
  have permits := r.rights.permits (n:=n) r.layout unique ctx bodies ⟨sub,see,chosen⟩
  have issued : IssuedPolicy g n := ⟨permits,r.shares n see,policy,fun _ => supplied.narrow sub,r.interfaces plan⟩
  obtain ⟨_,cert⟩ := issued.implicit ctx bodies (CallFrame.inferred_valid g) r.records unique ⟨q,entry,impl⟩
  exact ⟨⟨_,cert.typed⟩,certify_iff.mpr ⟨_,cert⟩⟩

theorem specialized (library : Templates.Library) (accepted : Vive.Core.check raw = .ok p) (cb : Protocol.Callback.Declared raw.procs)
    (run : p.specializeRoots roots = .ok (g,named)) (inputs : Inputs p)
    (entry : g.findProc? root = some q) (impl : body q) : Typed g root := by
  obtain ⟨_,reported,grants⟩ := Protocol.source accepted run
  have meta := (Protocol.Callback.checked accepted cb).selected run
  have src := selected library accepted inputs run meta.providers.calls reported (findDecl?_member entry).1
  exact src.certified (Packages.WorkerLookup.specialized run) (Packages.Preparation.selected_names library run)
    reported grants meta (fun _ mem b => specialized_source (check_published accepted) run mem b) entry impl

theorem Inputs.ofLexical (meta : Protocol.Callback.Lexical p) (roles : Packages.Resolution.Roles.CheckedForms p) :
    Inputs p := by
  refine ⟨meta.external,roles,?_⟩
  intro name all wanted image g mk run
  have next_ := meta.rechecked mk run
  exact ⟨next_.external,fun _ m => next_.unlinked m⟩

theorem inputs (loaded : Vive.Compiler.fromFiles files = .ok p) : Inputs p :=
  Inputs.ofLexical (Protocol.Callback.Lexical.files loaded) (fun _ h => Packages.Resolution.Roles.fromFiles loaded h)

def KeepsProcedures (configure : Program → Result Program) :=
  ∀ {p raw}, configure p = .ok raw → raw.procs = p.procs

theorem plain : KeepsProcedures pure := fun h => by cases h; rfl

def SelectionsTyped (p : Checked) :=
  ∀ {roots g named}, p.specializeRoots roots = .ok (g,named) →
    ∀ {name q}, g.findProc? name = some q → body q → Typed g name

theorem SelectionsTyped.prepared (proof : SelectionsTyped p) (picked : p.prepareRoots root = .ok (g,named))
    (entry : g.findProc? root = some q) (impl : body q) : Typed g root := by
  rw [Surface.RootSelection.cached_eq] at picked
  exact proof ((Surface.RootSelection.singleton_iff p root).mpr picked) entry impl

def CompilerLaw :=
  ∀ {modules cfg p}, KeepsProcedures cfg → Vive.Compiler.check modules cfg = .ok p → SelectionsTyped p

/-- Procedure-preserving configuration retains the source evidence needed to
    certify every concrete body in every successful selection. -/
theorem compiler : CompilerLaw := by
  intro modules cfg p keep read roots g named picked name q hit impl
  obtain ⟨source,decl,run⟩ := Result.bind_ok read
  obtain ⟨raw,set,run⟩ := Result.bind_ok run
  have same := keep set
  have cb := Protocol.Callback.modules decl
  have hdr := Protocol.Callback.Claim.modules (claim:=.authored) decl
  have parsed := Packages.Resolution.Roles.declarations decl
  unfold Packages.Codec.Issued.Parsed at parsed
  rw [←same] at cb hdr parsed
  have roles : Packages.Resolution.Roles.CheckedForms p := fun _ mem => Packages.Resolution.Roles.checked parsed run mem
  have meta := Protocol.Callback.Lexical.checked run cb hdr
  exact specialized Templates.supplied run cb picked (Inputs.ofLexical meta roles) hit impl

theorem CompilerLaw.files (ok : CompilerLaw) (cfg : KeepsProcedures configure)
    (loaded : Vive.Compiler.fromFiles fs configure = .ok p) : SelectionsTyped p := by
  obtain ⟨_,_,run⟩ := Result.bind_ok loaded
  exact ok cfg run

/-- Every local worker in an ordinary source selection has a
    declarative annotation and passes independent certification. -/
theorem workers (loaded : Vive.Compiler.fromFiles files = .ok p)
    (picked : p.specializeRoots roots = .ok (g,named)) (member : q ∈ g.procs) (impl : body q) :
    Typed g q.decl.name :=
  compiler.files plain loaded picked (Packages.WorkerLookup.specialized picked _ member) impl

/-- Every concrete local root successfully prepared from ordinary
    source files admits a declarative typing certificate. -/
theorem prepared (loaded : Vive.Compiler.fromFiles files = .ok p)
    (picked : p.prepareRoots root = .ok (g,named))
    (entry : g.findProc? root = some q) (impl : body q) : Typed g root :=
  SelectionsTyped.prepared (compiler.files plain loaded) picked entry impl

open Packages

private theorem inventory (run : lowerKeys p name = .ok graph) :
    ∃ roots, Instances.Workers graph roots ∧ WorkerLookup.Exact graph := by
  obtain ⟨all,_,run⟩ := Result.bind_ok run
  obtain ⟨_,made,eq⟩ := Result.bind_ok run
  cases eq
  rcases lowerInstances_prune made with ⟨bad,_⟩ | ⟨_,img,base,_,built,ok,_,pruned⟩
  · contradiction
  obtain ⟨roots,workers⟩ := Instances.prune_inventory pruned
  exact ⟨roots,workers,WorkerLookup.pruned pruned⟩

theorem forced (src : Vive.Compiler.fromFiles files = .ok p)
    (run : lowerKeys p root = .ok graph) (entry : graph.findProc? root = some q) (impl : body q) :
    Typed graph root := by
  have lib := Templates.supplied
  obtain ⟨all,wanted,image,r,made,again,cut⟩ := lowerKeys_build run
  obtain ⟨_,workers,known⟩ := inventory run
  have targets := Preparation.lowered_targets run
  have inputs := IssuedProjection.inputs src
  have cb := (Protocol.Callback.Lexical.files src).toRecorded
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,accepted⟩ := Result.bind_ok src
  have distinct := image.recheck_unique again
  have pick := selection_pruned distinct cut
  have fresh := inputs.rebuilt _ _ _ _ _ made again
  have plain := Resolution.Roles.recheck inputs.roles (.inr lib) made again
  have methods := pick.methods.trans plain
  have source_ := IssuedProjection.rechecked lib accepted made again plain fresh
  have before := Protocol.Issuer.rechecked again
  obtain ⟨_,reported,grants⟩ := Protocol.pruned before (fun _ mem => before.unboundGates (image.recheck_unbound made again) mem)
    cut (Preparation.inventory_sites workers known) targets
  obtain ⟨sig,mono⟩ := Images.pruned cut (Images.fromSource accepted made (.inr lib) again)
  have meta := Protocol.Callback.pruned (Protocol.Callback.rechecked cb made again) cut
  have projected := source_.project pick (IssuedProjection.project_pruned cut distinct) targets known mono sig
    meta.providers.calls methods workers reported
  exact projected.certified known (Preparation.lowered_names lib run) reported grants meta (fun _ mem b => lowered_source run mem b) entry impl

end IssuedProjection

end ViveProofs.Typing.Producer
