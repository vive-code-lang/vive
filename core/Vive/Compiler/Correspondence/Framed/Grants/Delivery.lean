-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Image
import Vive.Compiler.Correspondence.Framed.CallHistory

/-! At a reached invocation every represented grant has an origin
    in the present source place. Both coordinates come from ordered
    visits in this same evaluation. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core Reference
open Frame.Order (Actual Event Visit Reached)
variable {q : CheckedProc} {p : Frame.Order.Program} {pc : Nat} {policy : RunPolicy} {start s : Slots} {log : List Event}

/-- A descriptor is issued by a local opening or returned by a
    checked worker that forwards the exact projected range. -/
inductive Delivery (s : Slots) (log : List Event) (dst : Nat) : Method → Reference.Value → Prop where
  | opened {effect : Reference.Effect} (source : raw = v ∨ raw = .reference v) (image : Image s raw m method item effect.mem)
      (observed : Event.primitive m effect ∈ log) (received : liveAt s dst = .ok item) : Delivery s log dst method v
  | returned (b : Siblings.Call) (place : b.dst = dst) (mode : b.method? = some method) (observed : b.Receipt s log v child)
      (received : liveAt s dst = .ok (.byteView child)) : Delivery s log dst method (.byteView v)

def Contains (s : Slots) (log : List Event) (slot : Nat) (path : Core.PlacePath) (dst : Nat) : Option Method → Prop
  | none => readPlace s slot path = liveAt s dst
  | some m => ∃ v, readPlace s slot path = .ok v ∧ Delivery s log dst m v

theorem Published.contains {slot : Nat} (h : Published m s slot path dst log) : Contains s log slot path dst (some m) := by
  obtain ⟨v,_,_,_,_,read,raw,image,event,held⟩ := h
  exact ⟨v,read,.opened raw image event held⟩

private theorem twice {a b c : ByteView} (ab : a.window 0 n = some b) (bc : b.window 0 n = some c) : b = c := by
  unfold ByteView.window at ab bc
  split at ab <;> try contradiction
  split at bc <;> try contradiction
  cases Option.some.inj bc
  cases Option.some.inj ab
  simp

/-- Two openings with the same width give the final descriptor the
    same extent as the intermediate raw view. -/
private theorem repeated {slot raw dst size : Nat} (a : Published (.window size) s slot {} raw log)
    (b : Published (.window size) s raw {} dst log) : Published (.window size) s slot {} dst log := by
  obtain ⟨v,x,u,m,e,read,ref,image,seen,first⟩ := a
  obtain ⟨w,y,z,k,f,raw_,src,other,noted,last⟩ := b
  rw [Custody.read_select,first] at raw_
  cases raw_
  cases image with
  | bytes hx ax sx vx =>
    cases other with
    | bytes hy ay sy vy =>
      cases ax
      cases ay
      rcases src with same | other
      · cases same
        cases hy
        cases Except.ok.inj (sx.symm.trans sy)
        have eq := twice vx vy
        rw [←eq] at last
        exact ⟨v,_,_,_,_,read,ref,.bytes hx rfl sx vx,noted,last⟩
      · rw [hy] at other
        contradiction

theorem Carrier.image {slot dst : Nat} {path : Core.PlacePath} (h : Carrier g q args slot path dst operand method) (size : start.size = q.decl.slots.length)
    (path_ : Actual g q policy start pc s log) (call : q.code[pc]? = some (.step (.call name_ ts args ws) a b))
    (use_ : operand ∈ args) : Contains s log slot path dst method := by
  cases h with
  | same e route =>
    simp only [Contains,e,route,Custody.read_select]
    cases liveAt s dst <;> rfl
  | bridge size_ raw bare first last =>
    subst path
    exact (repeated ((first.issued size path_ call use_).image size first.1)
                    ((last.issued size path_ call use_).image size last.1)).contains
  | sibling b bare parent child valid =>
    subst path; subst slot
    obtain ⟨v,sub,seen,held⟩ := valid.delivered size path_ call
    have primary : readPlace s b.parent {} = .ok (.byteView v) := by rw [Custody.read_select,seen.current.1]; rfl
    cases mode : b.method?
    · have nil : b.part? = none := by simpa [Siblings.Call.method?] using mode
      have eq : sub = v := by simpa [nil,Portion] using seen.current.2
      exact primary.trans (eq ▸ child ▸ held).symm
    · exact ⟨.byteView v,primary,.returned b child mode seen (child ▸ held)⟩
  | issued r e route target cert _ =>
    subst slot; subst path; subst dst
    exact ((cert.issued size path_ call use_).image size cert.1).contains

def Samples (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy) (start s : Slots) (log : List Event)
    (seen : Nat → Visit) (b : Bounds) :=
  b.first.Reads p q policy start s log seen ∧ b.count.Reads p q policy start s log seen ∧
    (seen b.first.ready).events <+: (seen b.count.first).events

theorem Requested.read {b : Bounds} (ok : Requested p q pc terms (some b)) (size : start.size = q.decl.slots.length)
    (pts : Capture.Record p q policy start s log pc seen) : Samples p q policy start s log seen b := by
  cases ok with
  | subrange i n order => exact ⟨i.value.read size pts,n.value.read size pts,i.value.ordered n.value pts order⟩

structure Presented (x : Bound plan inv p q e input) (policy : RunPolicy) (start s : Slots) (log : List Event)
    (seen : Nat → Visit) : Prop where
  image : Contains s log x.slot x.path x.supply.full x.supply.method
  projection : Contains s log x.supply.full {} x.descriptor x.supply.projection
  bounds : ∀ b, x.window = some b → Samples p q policy start s log seen b
  opened : ∀ i n b, localCut input x.method = some (i,n) → x.window = some b →
    readArg s i = readArg s b.first.saved ∧ readArg s n = readArg s b.count.saved

theorem Bound.presented (x : Bound plan inv p q e input) (applied : inv.Applied ctx s name_ ts args ws)
    (size : start.size = q.decl.slots.length) (visit : Actual p.graph q policy start pc s log)
    (call : q.code[pc]? = some (.step (.call name_ ts args ws) y no))
    (reached : Reached p q inv.pc pc) (pts : Capture.Record p q policy start s log inv.pc seen) : Presented x policy start s log seen := by
  obtain ⟨_,_,_,_,use_⟩ := x.actual
  have here := List.mem_of_getElem? use_
  rw [←applied.2.2.1] at call
  refine ⟨?_,x.supply.cut.image size visit call here,?_,?_⟩
  · rcases x.supply.owner with full | ⟨_,_,_,eq,checked⟩
    · exact full.image size visit call here
    rw [eq]
    exact ((checked.issued size visit reached).image size checked.1).contains
  · intro bounds eq
    have ok := x.request
    rw [eq] at ok
    cases ok with
    | same _ request => exact request.read size pts
    | cells _ request _ _ _ => exact request.read size pts
  · intro first count b opened requested
    have same := x.coordinates pc reached
    change sameBounds _ (localCut input x.method) x.window at same
    simp only [sameBounds,opened,requested,Option.all_some,Bool.and_eq_true] at same
    have known := Frame.Homes.knowledge size visit.visit
    exact ⟨Frame.Homes.same_read same.1 known,Frame.Homes.same_read same.2 known⟩

end Vive.Compiler.Correspondence.Framed.Grants

namespace Vive.Compiler.Correspondence.Framed
open Core Reference
open Frame.Order (Actual Reached)

theorem Body.Properties.grants_at {b : Body src ctx graph q} {pc : Nat} {start : Slots}
    (props : b.Properties) (h : readProgram src q.decl.origin = .ok prog)
    (size : start.size = q.decl.slots.length) (visit : Actual graph q policy start pc slots log)
    (call : q.code[pc]? = some (.step (.call n ts args ws) y no)) :
    ∃ i seen, Reached (Frame.Expansion.source b) q i pc ∧
      Capture.Record (Frame.Expansion.source b) q policy start slots log i seen ∧
      ∀ plan ∈ prog.calls.toList, ∀ inv, plan.call b.script = .ok inv → inv.pc = i →
        inv.Applied ctx slots n ts args ws ∧
        ∀ pair ∈ plan.arguments.expanded.zip plan.arguments.inputs, Grants.Needed pair →
          ∃ x : Grants.Bound plan inv (Frame.Expansion.source b) q pair.1 pair.2,
            Grants.Presented x policy start slots log seen := by
  obtain ⟨i,reached,projected,all⟩ := b.applied size visit call
  obtain ⟨seen,pts⟩ := projected.points
  rw [size] at pts
  refine ⟨i,seen,reached,pts,?_⟩
  intro plan member inv hit key
  subst i
  have applied := all inv (Invocation.between_form hit) rfl
  refine ⟨applied,?_⟩
  intro pair mem marked
  obtain ⟨x⟩ := ((props.calls prog h _ member).protection hit).2.2 pair mem marked
  exact ⟨x,x.presented applied size visit call reached pts⟩

end Vive.Compiler.Correspondence.Framed
