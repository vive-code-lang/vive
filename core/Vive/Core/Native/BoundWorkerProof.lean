-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.BoundWorker
import Vive.Core.Optimize.Elision.Provider

/-! The selected fields of a prepared call agree, in order, with the
    ordinary linked operands. The typed argument plan transports either a
    location or the bits of a retained formal. Each activation interprets
    its own locations, including those of the re-entered worker. -/
namespace Vive.Core.Native.BoundWorker
open Reference

/-- Address identity holds throughout an activation. The contents may vary,
    and multiple slots may denote the same address. -/
structure Active (α β : Type) (caller : Caller) where
  address : Nat → α
  initial : Nat → β
  now : Nat → β
  same : ∀ i, caller.values.contains i → initial i = now i

def Active.ofHistory (e : Emitter) (edit? : Option ResidentCall) (address : String → α)
    (evidence : InputPlan.Held program inputs grant)
    (member : e.proc ∈ program.procs) (roles : e.valueInputs = inputs.getD e.proc.decl.name [])
    (execution : Provider.History program policy grant e.proc start pc current) :
    Active α (Option (Option Value)) (.rendered e edit?) :=
  ⟨ address ∘ e.place, (start[·]?), (current[·]?), fun i kept =>
     (evidence.source member execution i (roles ▸ (show i ∈ e.valueInputs by
       simpa [Caller.rendered,e.supplied.property,Std.HashSet.contains_ofList] using kept))).symm⟩

abbrev Carrier (α β : Type) := α ⊕ β

def Source.read (s : Source) (address : Nat → α) (values : Nat → β) : Carrier α β :=
  if s.value then .inr (values s.slot) else .inl (address s.slot)

def Source.load (s : Source) (frame : Active α β c) :=
  s.read frame.address frame.initial

def Active.operand (frame : Active α β c) (worker : LinkedWorker) (i : Nat) :=
  (Source.linked (.ofList worker.retained) c.proc.decl.args.toArray[i]! i).read frame.address frame.now

def Received (outer : Active α β o) (inner : Active α β n) (position : Nat) (arg : Argument) : Prop :=
  match arg.passing with
  | .value => inner.initial position = outer.now arg.slot
  | .address => inner.address position = outer.address arg.slot
  | _ => True

variable {s picked : Source} {arg : Argument} {caller : Caller} {via : Bool}

private theorem pass_usable (h : s.pass? arg caller via = some picked) :
    s.usable arg caller via = true ∧ picked = Source.mk arg.slot s.value := by
  unfold Source.pass? at h
  split at h
  · exact ⟨by assumption,(Option.some.inj h).symm⟩
  · contradiction

private theorem pass_plain (h : s.pass? arg caller via = some picked) :
    (s.value = true ∧ arg.passing = .value ∧ caller.values.contains arg.slot = true) ∨
    (s.value = false ∧ arg.passing = .address) := by
  have usable := (pass_usable h).1
  cases v : s.value <;> cases p : arg.passing <;> simp [Source.usable,v,p] at usable <;> simp
  exact usable.2.2

/-- The expression placed in the frame before the raw C cast is exactly
    the one used by the typed call, including its absence of a guard. -/
theorem Source.renders (h : s.pass? arg caller via = some picked) (e : Emitter) :
    arg.render e false = (picked.expression e,none) := by
  rw [(pass_usable h).2]
  rcases pass_plain h with ⟨v,p,_⟩ | ⟨v,p⟩ <;> simp [Source.expression,Argument.render,p,v]

private theorem same_argument {outer : Active α β o} {inner : Active α β n}
    (h : s.pass? arg o via = some picked) (call : Received outer inner s.slot arg) :
    picked.load outer = s.load inner := by
  rw [(pass_usable h).2]
  rcases pass_plain h with ⟨v,p,held⟩ | ⟨v,p⟩
  · have eq : inner.initial s.slot = outer.now arg.slot := by simpa [Received,p] using call
    simp [Source.load,Source.read,v,eq,outer.same arg.slot held]
  · have eq : inner.address s.slot = outer.address arg.slot := by simpa [Received,p] using call
    simp [Source.load,Source.read,v,eq]

/-- Interpret the selected plan along a single invocation. The identity of
    a physical address is provided by the ordinary native storage plan. -/
inductive Path (base : Active α β first) (worker : LinkedWorker) :
    {c : Caller} → {f : Fields} → {steps : Via} → Plan worker first c f steps → Active α β c → Prop where
  | leaf : Path base worker .leaf base
  | hop {o n : Caller} {outer : Active α β o} {inner : Active α β n}
      {prior : Plan worker first n fields steps}
      (child : Path base worker prior inner) (edge : o.actuals n pc = some actual) (through : Bool)
      (passes : ∀ j arg, actual j = some arg → Received outer inner j arg) :
      Path base worker (.hop prior o pc through edge) outer

private theorem first {base : Active α β c} (h : (Fields.initial worker c).lookup i = some s) :
    s.load base = base.operand worker i := by
  let slots := c.proc.decl.args.toArray
  let src := Source.linked (Std.HashSet.ofList worker.retained) slots[i]! i
  simp only [Fields.lookup, Fields.initial, Array.getElem?_mapIdx] at h
  cases at_ : c.proc.decl.args.toArray[i]? with
  | none => rw [at_] at h; contradiction
  | some slot =>
    rw [at_] at h
    have value : slots[i]! = slot := by
      simp only [slots, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, at_, Option.getD_some]
    have picked : (if src.value == c.values.contains i then some src else none) = some s := by
      simpa [src, value] using h
    split at picked
    next kept =>
      rw [← Option.some.inj picked]
      change src.read base.address base.initial = src.read base.address base.now
      unfold Source.read
      split
      · have held : c.values.contains i := by simpa [*] using kept
        exact congrArg Sum.inr (base.same i held)
      · rfl
    next => contradiction

private theorem lookup_forward (fields : Fields) (arg via caller i) :
    (fields.forward arg caller via).lookup i = (fields.lookup i).bind (·.forward? arg caller via) := by
  simp only [Fields.lookup, Fields.forward, Array.getElem?_map]
  cases fields[i]? <;> simp

variable {c outer : Caller} {plan : Plan w c outer fields steps} {base : Active α β c} {active : Active α β outer}

theorem Path.receives (p : Path base w plan active)
    (h : fields.lookup i = some s) : s.load active = base.operand w i := by
  induction p generalizing s with
  | leaf => exact first h
  | hop child edge through passes ih =>
    rw [lookup_forward] at h
    obtain ⟨prior,hit,got⟩ := Option.bind_eq_some.mp h
    obtain ⟨v,found,used⟩ := Option.bind_eq_some.mp got
    exact (same_argument used (passes prior.slot v found)).trans (ih hit)

theorem Path.ordered {saved : Positions} {selected : List Source}
    (p : Path base w plan active) (ok : fields.choose? saved = some selected) :
    selected.map (·.load active) = saved.map (base.operand w) := by
  unfold Fields.choose? at ok
  induction saved generalizing selected with
  | nil => cases Option.some.inj ok; rfl
  | cons i rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x,lookup,tail⟩ := Option.bind_eq_some.mp ok
    obtain ⟨xs,child,more⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj more
    simp [p.receives lookup, ih child]

/-- The provider receives the same complete prefix of captured fields and
    the same remaining inputs. This applies to either exit and arbitrary
    effects on the supplied storage. -/
theorem Route.call_eq (r : Route) {base : Active α β r.first} {active : Active α β r.here}
    (p : Path base r.worker r.checked active) (ok : r.fields.choose? saved = some selected)
    (call : List (Carrier α β) → γ → σ → δ) (remaining : γ) (state : σ) :
    call (selected.map (·.load active)) remaining state = call (saved.map (base.operand r.worker)) remaining state := by
  rw [p.ordered ok]

end Vive.Core.Native.BoundWorker
