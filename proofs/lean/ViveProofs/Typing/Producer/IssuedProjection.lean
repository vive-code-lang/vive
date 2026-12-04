-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Selected
import ViveProofs.Packages.Resolution.Roles.Table
import ViveProofs.Typing.Producer.PermissionProjection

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

theorem checked (ok : Vive.Core.check raw = .ok p) (mono : Monomorphic p) (methods : p.methods = [])
    (ext : Requirements.External p) : Source p := by
  have logic := Signature.logical (fun q m => check_signatures ok q m (CallFrame.infer p)) mono
  exact ⟨check_nominals ok,admitted_nominal ok,fun _ _ m => check_interface ok m _,SharedProjection.checked ok mono methods,
    PermissionProjection.checked ok ⟨methods,logic⟩ ext⟩

structure Suppliers (p : Checked) : Prop where
  metadata : Requirements.External p
  unlinked : ∀ q ∈ p.procs, ∀ w, q.decl.nativeLeaf ≠ some (.linked w)

theorem rechecked (library : Templates.Library) (accepted : Vive.Core.check raw = .ok p)
    (loaded : ConcreteImage.build p name all wanted = .ok image) (again : image.recheck = .ok r)
    (methods : r.methods = []) (ext : Suppliers r) : Source r := by
  obtain ⟨sig,mono⟩ := Images.fromSource accepted loaded (.inr library) again
  have plain : Admission.Ordinary r := ⟨methods,Signature.logical (fun q m => sig q m (CallFrame.infer r)) mono⟩
  exact ⟨image.recheck_nominals again,rechecked_nominal again,fun _ _ m => recheck_interface again m (sig _ m _),
    SharedProjection.rechecked again mono plain ext.unlinked,
    PermissionProjection.rechecked again plain ext.metadata (Protocol.imageGrants loaded again) sig⟩

private def ReturnsLive (q : CheckedProc) :=
  ∀ i ∈ q.decl.requiredReadOnly, Found q.decl.args[i]? fun s => s.live

private theorem interfaces (old : ∀ plan q, q ∈ p.procs → Interface p plan q) (retain : Selection p g)
    (types : Images.Signatures g) (known : Packages.WorkerLookup.Exact g) (cb : Requirements.Callbacks g)
    (plain : g.methods = []) (workers : Packages.Instances.Workers g roots) :
    ∀ plan q, q ∈ g.procs → Interface g plan q := by
  intro plan q mem
  obtain ⟨a,src,same⟩ := retain.worker q mem
  obtain ⟨_,lives,callback,shape⟩ := old plan a (findDecl?_member src).1
  refine ⟨types q mem plan,(congrArg ReturnsLive same).mp lives,?_,(congrArg CodeShape same).mp shape⟩
  rintro ⟨name,ts⟩ hit
  have seen : q.decl.callback = some (name,ts) := Option.mem_toList.mp hit
  have contract := congrArg (fun q : CheckedProc => q.decl.callback) same
  change a.decl.callback = q.decl.callback at contract
  have call : q.Invokes name ts := .inr ⟨cb q mem (by simp [seen]),seen⟩
  obtain ⟨child,found⟩ := Packages.Preparation.retained_call workers (known q mem) call (by rw [plain]; rfl)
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
  rights : PermissionProjection.Rights p names

theorem Source.project (src : Source p) (pick : Selection p g) (paths : Capabilities.Projection p g)
    (targets : Packages.Preparation.Targets g) (known : Packages.WorkerLookup.Exact g)
    (typed : Images.Signatures g) (cb : Requirements.Callbacks g) (plain : g.methods = [])
    (workers : Packages.Instances.Workers g roots) (reported : g.faultingProcs = .ok names) :
    Ready g names := by
  have faces := IssuedProjection.interfaces src.interfaces pick typed known cb plain workers
  refine ⟨pick.records.symm ▸ src.layout,pick.records.symm ▸ src.records,faces,?_,src.rights.selected paths pick targets reported⟩
  exact fun _ vis => src.inputs.selected pick targets known (fun b m => (faces (CallFrame.infer g) b m).2.2.2) vis

private theorem project_reuse (used : sourceGraph? p all = .ok (some g)) : Capabilities.Projection p g := by
  obtain ⟨_,kept⟩ := Packages.WorkerLookup.reused used
  exact fun q m => ⟨q,kept q m,.same⟩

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
  rebuilt : ∀ name all wanted image g, ConcreteImage.build p name all wanted = .ok image → image.recheck = .ok g → Suppliers g



theorem selected (library : Templates.Library) (accepted : Vive.Core.check raw = .ok p) (inputs : Inputs p)
    (run : p.specializeRoots roots = .ok (g,named)) (reused : named = [] → Monomorphic p)
    (methods : g.methods = []) (cb : Requirements.Callbacks g) (reported : g.faultingProcs = .ok names)
    (mem : q ∈ g.procs) : Ready g names := by
  have known := Packages.WorkerLookup.specialized run
  have targets := Packages.Preparation.targets run
  have sig := (Images.specialized library accepted run).1
  have workers := (Packages.Instances.native run).workers
  rcases Images.paths run with absent | ⟨all,unnumbered,keep⟩ | ⟨key,all,wanted,image,r,made,again,cut⟩
  · simp [absent] at mem
  · have pick := selection_reused keep
    have src := checked accepted (reused unnumbered) (pick.methods.symm.trans methods) inputs.initial
    exact src.project pick (project_reuse keep) targets known sig cb methods workers reported
  have distinct := image.recheck_unique again
  have pick := selection_pruned distinct cut
  have fresh := inputs.rebuilt _ _ _ _ _ made again
  have src := rechecked library accepted made again (pick.methods.symm.trans methods) fresh
  exact src.project pick (project_pruned cut distinct) targets known sig cb methods workers reported

theorem Ready.certified (r : Ready g names) (known : Packages.WorkerLookup.Exact g)
    (unique : (g.procs.map (·.decl.name)).Nodup) (reported : g.faultingProcs = .ok names)
    (supplied : Protocol.Granted g (.ofList names)) (cb : Protocol.Callback.Recorded g)
    (source : ∀ b ∈ g.procs, body b → WorkerSource g b) (state : ∀ b ∈ g.procs, body b → Storage g b)
    (entry : g.findProc? root = some q) (impl : body q) :
    (∃ n, WellTyped g root n) ∧ (certify g root).isOk := by
  let plan := CallFrame.infer g
  have types : Images.Signatures g := fun b m use => (r.interfaces use b m).1
  have bodies : Bodies g plan := by
    intro b m code
    exact (source b m code).recognized
      ⟨(state b m code).inspected,.inr (.inr ⟨types b m plan,r.records.fields⟩),r.rights.positions r.layout types m code⟩
  obtain ⟨table,ctx⟩ := bodies.contexts
  let seed : Notes := {plan,frames := table}
  obtain ⟨s,run⟩ := Faults.terminates g seed
  let n := {seed with faulty := s}
  have see := Protocol.visits (n:=n) ctx known
  have chosen : Faults.collect g n = .ok n.faulty := run
  obtain ⟨policy,least⟩ := Faults.collected chosen
  have sub := least _ (Requirements.named_policy reported see cb.providers.calls (cb.visible n))
  have permits := r.rights.permits (n:=n) r.layout unique ctx bodies sub
  have issued : IssuedPolicy g n := ⟨permits,r.shares n see,policy,fun _ => supplied.narrow sub,r.interfaces plan⟩
  obtain ⟨_,cert⟩ := issued.implicit ctx bodies (CallFrame.inferred_valid g) r.records unique ⟨q,entry,impl⟩
  exact ⟨⟨_,cert.typed⟩,certify_iff.mpr ⟨_,cert⟩⟩

theorem specialized (library : Templates.Library) (accepted : Vive.Core.check raw = .ok p) (cb : Protocol.Callback.Declared raw.procs)
    (run : p.specializeRoots roots = .ok (g,named)) (inputs : Inputs p) (reused : named = [] → Monomorphic p) (methods : g.methods = [])
    (state : ∀ b ∈ g.procs, body b → Storage g b) (entry : g.findProc? root = some q) (impl : body q) :
    (∃ n, WellTyped g root n) ∧ (certify g root).isOk := by
  obtain ⟨_,reported,grants⟩ := Protocol.source accepted run
  have meta := (Protocol.Callback.checked accepted cb).selected run
  have src := selected library accepted inputs run reused methods meta.providers.calls reported (findDecl?_member entry).1
  exact src.certified (Packages.WorkerLookup.specialized run) (Packages.Preparation.selected_names library run)
    reported grants meta (fun _ mem b => specialized_source (check_published accepted) run mem b) state entry impl

theorem inputs (meta : Protocol.Callback.Lexical p) : Inputs p := by
  refine ⟨meta.external,?_⟩
  intro name all wanted image g mk run
  have next_ := meta.rechecked mk run
  exact ⟨next_.external,fun _ m => next_.unlinked m⟩

/-- Source loading and public selection, with a declaration restriction
    on the unnumbered path. Generated graphs derive their method-free
    table from the disjointness of lexical methods and providers. -/
theorem prepared (library : Templates.Library) (loaded : Vive.Compiler.fromFiles files = .ok p)
    (picked : p.prepareRoots root = .ok (g,named)) (ordinary : named = [] → Monomorphic p ∧ p.methods = [])
    (state : ∀ b ∈ g.procs, body b → Storage g b) (entry : g.findProc? root = some q) (impl : body q) :
    (∃ n, WellTyped g root n) ∧ (certify g root).isOk := by
  obtain ⟨_,_,run⟩ := Result.bind_ok loaded
  obtain ⟨_,decl,run⟩ := Result.bind_ok run
  rw [Surface.RootSelection.cached_eq] at picked
  have sel := (Surface.RootSelection.singleton_iff p root).mpr picked
  have methods : g.methods = [] := by
    rcases Packages.Resolution.Roles.files_specialized loaded library sel with ⟨eq,same⟩|empty
    · exact eq.trans (ordinary same).2
    exact empty
  exact specialized library run (Protocol.Callback.modules decl) sel
    (inputs (Protocol.Callback.Lexical.files loaded)) (fun h => (ordinary h).1) methods state entry impl

end IssuedProjection

end ViveProofs.Typing.Producer
