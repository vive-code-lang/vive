-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Hosted.Contract
import Vive.Core.Native.Transfers.Retention
import Vive.Compiler.Optimization.Retention

/-! The word provider induces the ordinary staged ABI. Its obligation
    to initialize the published cells implies the optimizer's complete
    ownership supply contract. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference
open Vive.C.Scalar.Foreign (Reply Host)
open ScalarC.Hosted
variable {registry : Catalog} {d : Proc} {p : Checked} {reply : Reply} {i : Nat}

@[simp] theorem port_live (ok : Bool) (s : Slot) : (Port.of d s).live ok = d.liveOnExit ok s := by cases ok <;> rfl

@[simp] theorem length_ports (d : Proc) : (ports d).length = d.args.length := List.length_map ..

theorem port_find (arg : d.args[i]? = some a) : (ports d)[i]? = some (Port.of d a) := by simp [ports,arg]

theorem staged_at (inside : i < n) : (staged n reply)[i]! = (reply.get i).map Value.word := by
  rw [getElem!_pos _ _ (by simp [staged,inside])]
  simp only [staged,Array.getElem_ofFn]

theorem produced (d : Proc) (s : Slots) (r : Reply) :
    produce (ports d) s r = Provider.commit d s (staged d.args.length r) r.ok := by
  apply Array.ext
  · simp [produce,Provider.commit]
  · intro i hi hj
    have h : i < d.args.length := by simpa [Provider.commit] using hj
    simp [produce,Provider.commit,ports,staged_at h,port_live,show ∀ a, (Port.of d a).initial = a.live from fun _ => rfl]

theorem sees (covered : Covers registry p) (located : Machine.findProc p name = .ok q)
    (leaf : q.decl.nativeLeaf = some (.external sym)) (found : registry sym = some ps) :
    ps = ports q.decl ∧ Direct q.decl := by
  have hit : p.procs.find? (·.decl.name == name) = some q := by
    unfold Machine.findProc at located
    split at located
    · rename_i h
      cases located
      simpa using h
    · contradiction
  have ok := covered q (List.mem_of_find?_eq_some hit)
  simpa [Consistent,leaf,found] using ok

theorem written_of (stage : ∀ a ∈ d.args, a.live = false → a.ty = .word) (ok : Writes (ports d) reply) :
    Provider.Written (Provider.stored records) d reply.ok (staged d.args.length reply) := by
  intro a j posted
  obtain ⟨decl,empty,publish⟩ := Foreign.mem_exitWrites.mp posted
  have sends : (Port.of d a).write reply.ok := by
    simp only [Port.write,port_live]
    simpa [Port.of,empty,Proc.liveOnExit] using publish
  have ty : a.ty = .word := stage a (List.mem_of_getElem? decl) empty
  obtain ⟨n,num⟩ := Option.isSome_iff_exists.mp (ok j _ (port_find decl) sends)
  refine ⟨.word n,?_,?_⟩
  · rw [staged_at (List.getElem?_eq_some_iff.mp decl).1,num]; rfl
  · rw [ty]; exact .word

theorem written (words : Direct d) (ok : Writes (ports d) reply) :
    Provider.Written (Provider.stored records) d reply.ok (staged d.args.length reply) := written_of (fun a mem _ => by simpa using List.all_eq_true.mp words.1 a mem) ok

theorem supplies (cover : Covers registry p) (host : Supplies registry service) :
    Provider.Supplies p (oracle registry service) (FrameOccupancy.Composition.Supply p.records) := by
  intro name q leaf found native args m st out state reply
  cases leaf <;> try contradiction
  case external sym =>
    obtain ⟨ps,r,profile,call,rfl⟩ := reply
    obtain ⟨rfl,ok⟩ := sees cover found native profile
    rw [produced]
    have hostWrites := written (records := p.records) ok (host _ _ _ _ _ _ profile call)
    exact fun entry => hostWrites.ownership ok.2.1 (.start entry)

/-- Provider.commit reconstructs retained inputs from the original
    arguments on either exit, independently of the staged outputs. -/
theorem commit_byValue : Vive.Compiler.Optimization.ByValue d args ok (Provider.commit d args stagedValues ok) := by
  intro i h
  have arg := (Bool.and_eq_true_iff.mp h).2
  cases read : d.args[i]? with
  | none => simp [read] at arg
  | some slot =>
    simp only [read,Option.any_some,Bool.and_assoc,Bool.and_eq_true] at arg
    obtain ⟨_,live,_,yes,no⟩ := arg
    obtain ⟨ix,rfl⟩ := List.getElem?_eq_some_iff.mp read
    cases ok <;> simp [Provider.commit,ix,live,yes,no]

theorem supplies_values (cover : Covers registry p) (host : Supplies registry service) :
    Provider.Supplies p (oracle registry service) (Vive.Compiler.Optimization.Assumptions.byValue.grant p) := by
  intro name q leaf found native args m st out state reply
  refine ⟨supplies cover host name q leaf found native args m st out state reply,?_⟩
  cases leaf <;> try contradiction
  case external sym =>
    obtain ⟨ps,r,profile,_,rfl⟩ := reply
    obtain ⟨rfl,_⟩ := sees cover found native profile
    rw [produced]
    exact commit_byValue

end ViveProofs.Renderer.Hosted
