-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ambient.Request
import ViveProofs.Renderer.Views.Ambient.Outputs

/-! The numerical leaf’s typed result reinstates the caller and
    preserves all links to suspended frames. Its private handler
    receives numerical objects exclusively, so the descriptor
    backing and writable footprint survive either exit. -/
namespace ViveProofs.Renderer.Views.Ambient
open Vive Core Core.Reference Native.ViewC.Ambient
open Native.ViewC.Foreign (Catalog)
open C.Views.Ambient (effect numerical provider parameters cells values Services)
open Group (Current Stack Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit} {reg : Catalog}
variable {rule : Native.ViewC.Group.ExternalRule p u.definitions} {im : Native.ViewC.Group.Image p root symbol u .entire rule}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {scope : Interleaving.Addresses}
  {m before : Memory} {f : Native.ViewC.Group.Member p u.definitions} {start s : Slots}
  {pc : Nat} {c : C.Views.Slots} {loc : String} {ks : List Machine.Continuation} {ls : List C.Views.Program.Saved}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
  (stack : Stack im notes policy scope m f start ks ls) (bounds : Interleaving.Confined scope before m)

variable {q : CheckedProc} {xs : List Nat} {ws : List CallWindow} {y z : Nat}
  (b : Binding f loc q xs ws y z)
  (site : f.proc.code[pc]? = some (.step (.call q.decl.name [] xs ws) y z))

variable {parents : List (Nat × ByteView)} (opened : prepareCall s xs ws = .ok (some (passed b s,parents)))
open FrameOccupancy.Composition (Inputs)

include typed cur site opened in
theorem inputs : Inputs p.records q.decl (passed b s) :=
  cur.typed.arguments typed (Group.concrete im typed) site opened (by simpa using b.adapter.selected)

variable {out : Effect} {ret : C.Scalar.Store}

include typed cur stack bounds site opened in
theorem resume (post : Renderer.Floating.Hosted.Published (route b.adapter.leaf) (passed b s) m out ret) :
    Related im notes policy scope before (Hosted.received f.proc s xs parents y z ks out) (resumeAt b ret out.ok c m ls) := by
  let a := b.adapter
  let phys := values a.leaf.handler ret
  have init := inputs typed cur b site opened
  have selected : p.procs.find? (·.decl.name == q.decl.name) = some q := by simpa using a.selected
  have native := a.native
  have publish : out.slots = Provider.commit q.decl (passed b s) out.slots out.ok := by
    have eq := committed post
    rwa [b.adapter.same] at eq
  have spec : Typed.Parameters p.records q.decl (q.decl.liveOnExit out.ok) out.slots := by
    have h : Typed.Parameters p.records a.leaf.proc.decl (a.leaf.proc.decl.liveOnExit out.ok) out.slots := post.typed
    rwa [a.same] at h
  have promise : Typed.PromisedExit q.decl (passed b s) out.ok out.slots := by
    simp [Typed.PromisedExit,Proc.withoutRefusal,native]
  have act := cur.typed.foreign typed (Group.dispatch im typed) (Group.concrete im typed) site opened selected native promise spec
  have stage : Native.ViewC.Group.Staged p q.decl (passed b s) out.ok out.slots :=
    ⟨q,a.selected,rfl,by simp [native],init.arity,_,publish⟩
  have hist := cur.history.native site opened selected native stage
  have keep : Native.Transfers.Holds (Native.Transfers.demands xs b.plan.plan) (passed b s) out.slots := by
    rw [publish]
    have uses := b.plan.retention.staged (staged := out.slots) (ok := out.ok) a.selected (by simp [native]) init.arity
    exact ⟨uses.1,fun j chosen => uses.2 j (b.plan.retention.seed (List.mem_map_of_mem chosen))⟩
  have vac : Group.Within (footprint a.endpoint.vars phys) scope := by
    simpa [Native.ViewC.Group.Endpoint.vars,Adapter.endpoint] using (footprint_empty (handler := a.leaf.handler) (c := phys) (area := scope))
  obtain ⟨st,area⟩ := Group.regainWith b.plan opened keep cur.storage (received a.leaf post) cur.permits vac
  have count : b.plan.routes.length = a.leaf.handler.params.length := by
    simpa [Adapter.endpoint,parameters] using b.plan.binds.1.symm.trans (Group.size b.plan)
  have remote : ∀ i k v, i < b.plan.routes.length → phys[i]! ≠ some (.loan (some k) v) :=
    fun i k v h => no_loan i k v (count ▸ h)
  have edge : b.site.toInvocation.exit out.ok ∈ (C.Views.Block.call b.site).targets := by
    cases out.ok <;> simp [C.Views.Block.targets,C.Scalar.Invocation.exit]
  let parent : Current im notes policy scope m f start (if out.ok then y else z)
      (Group.restored s xs parents out.slots) (C.Views.Call.restore c phys b.plan.routes) (b.site.toInvocation.exit out.ok) :=
    ⟨cur.member,cur.gates,cur.received,by cases out.ok <;> first | exact b.plan.yes | exact b.plan.no,
      cur.trace.advance act hist (.call site _ _),Loans.restore_of cur.pins remote b.plan.placed b.found edge,C.Views.Normalized.restore cur.normalized b.plan.placed normalized,st,area,cur.calledOrdinal b.found edge b.plan.placed (.call site _ _),cur.resume b.found edge b.plan.placed⟩
  simp only [Hosted.received,post.same]
  exact .next parent stack bounds

end ViveProofs.Renderer.Views.Ambient
