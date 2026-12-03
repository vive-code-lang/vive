-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join.Typing
import ViveProofs.Typing.Producer
import ViveProofs.Typing.Principal

/-! Couple a source flow run to one declarative solution. A source
    input fits the solution at its PC. Each source emission respects
    the solution, and every declarative edge is represented by a
    source emission. The final source inputs then form a solution
    at least as precise as the one they were compared with. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing
open Vive.Core.Check.Flow (Arrivals Payload Config Edge Issues)

private theorem home_weakens (s : Slot) : Weakens (Admission.home s) = Weakens s := by
  unfold Admission.home Admission.unpool
  split <;> rfl

theorem Issued.aligned (built : Issued q c table) : Check.Join.Aligned (env p q.decl plan) c.slots := by
  rw [built.slots]
  constructor
  · simpa [env] using Admission.layout_size built.layout
  intro i hi
  have le := congrArg Weakens (Admission.layout_home built.layout i)
  rw [home_weakens,home_weakens] at le
  have target : i < q.decl.slots.length := by rw [Admission.layout_size built.layout]; simpa using hi
  have src : i < c.scope.decl.slots.length := by simpa using hi
  simpa [Env.slot,env,getElem!_def,target,src] using le

def Under (g : Env) (code : Array Instr) (upper : Flow.AtPC) (pc : Nat) (frame : Frame) : Prop :=
  pc < code.size ∧ ∃ point, upper pc = some point ∧ Fits g frame point.frame

abbrev Relation := Frame → Frame → Prop

structure Sending (g : Env) (valid : Nat → Frame → Prop)
    (pc : Nat) (s : Point) (ins : Instr) (children : List Edge) (rel : Relation := Fits g) : Prop where
  forward : ∀ e ∈ children, valid e.1 e.2.live
  back : ∀ k u, Next g pc s ins k u → ∃ e ∈ children, e.1 = k ∧ rel u.frame e.2.live

abbrev Step (g : Env) (code : Array Instr) (upper : Flow.AtPC) := Sending g (Under g code upper)

structure Discipline (g : Env) (slots : Array Slot) (valid : Nat → Frame → Prop) (rel : Relation := Fits g) : Prop where
  refl : ∀ {f}, f.size = g.slots.size → rel f f
  width : ∀ {pc f}, valid pc f → f.size = g.slots.size
  merge : ∀ {pc a b t}, valid pc a → valid pc b → Check.joinLive slots a b = .ok t →
    valid pc (t.getD a) ∧ rel a (t.getD a) ∧ rel b (t.getD a)

def Follows (g : Env) (valid : Nat → Frame → Prop) (pc : Nat) (p : Point) (ins : Instr) :=
  ∀ k out, Next g pc p ins k out → valid k out.frame

/-- The local correspondence required of the resolved source issuer
    and the allocated declaration at the same PC. The frame can be
    more precise than the chosen declarative context. -/
structure Simulates (c : Config) (g : Env) (code : Array Instr) (upper : Flow.AtPC) : Prop where
  start : ∀ s, c.slots.mapM (Check.entrySlot c.scope.decl) = .ok s → s = entry g
  step : ∀ pc p ins row children, upper pc = some p → code[pc]? = some ins → Fits g row.live p.frame →
    Issues c pc row children → Step g code upper pc {p with frame := row.live} ins children

theorem Under.width (h : Under g code u pc s) : s.size = g.slots.size := by
  obtain ⟨_,_,_,fits⟩ := h
  exact fits.1

theorem Under.join (spec : Flow.Solution g code upper) (slotsOk : Check.Join.Aligned g slots)
    (l : Under g code upper pc a) (r : Under g code upper pc b) (hit : Check.joinLive slots a b = .ok merged) :
    Under g code upper pc (merged.getD a) ∧ Fits g a (merged.getD a) ∧ Fits g b (merged.getD a) := by
  obtain ⟨bound,value,stored,left⟩ := l
  obtain ⟨_,_,found,right⟩ := r
  cases Option.some.inj (stored.symm.trans found)
  have scope := spec.scope pc (List.mem_range.mpr bound) value (by simp [stored])
  obtain ⟨x,y,f⟩ := Check.Join.fits_merge slotsOk scope.2 left right hit
  exact ⟨⟨bound,value,stored,f⟩,x,y⟩

theorem Under.discipline (spec : Flow.Solution g code upper) (slotsOk : Check.Join.Aligned g slots) :
    Discipline g slots (Under g code upper) := ⟨Fits.refl,Under.width,Under.join spec slotsOk⟩

private def order (h : Simulates c g code upper) (spec : Flow.Solution g code upper)
    (layout : Check.Join.Aligned g c.slots) : Check.Flow.FrameOrder c where
  valid := Under g code upper
  le := Fits g
  refl h := Fits.refl h.width
  trans := Fits.trans
  merge := Under.join spec layout
  sends valid emit := by
    obtain ⟨bound,p,found,fit⟩ := valid
    exact (h.step _ _ _ _ _ found (getElem?_pos code _ bound) fit emit).forward

def Refines (g : Env) (code : Array Instr) (upper : Flow.AtPC) (t : Arrivals) :=
  ∀ pc v, t pc = some v → Under g code upper pc v.live

theorem Issued.closed (built : Issued q c t) (real : 0 < q.code.size) (spec : Flow.Solution g q.code upper)
    (layout : Check.Join.Aligned g c.slots) (sim : Simulates c g q.code upper) :
    Refines g q.code upper t ∧ Check.Flow.Includes c (Fits g) t :=
  built.recorded.valid_includes (order sim spec layout)
    (by
      intro s hit
      obtain ⟨p,here,fit,_⟩ := spec.entry real
      exact ⟨real,p,here,(sim.start _ hit).symm ▸ fit⟩)
    (fun _ _ h => built.graph.size ▸ h.1)

/-- Keep the principal sparse fact with the latest source frame. -/
def annotate (upper : Flow.AtPC) (t : Arrivals) (pc : Nat) : Option Point := do
  let value ← upper pc
  let payload ← t pc
  return {value with frame := payload.live}

private theorem annotation (ok : Refines g code upper t) (found : annotate upper t pc = some p) :
    ∃ ctx row, upper pc = some ctx ∧ t pc = some row ∧ p = {ctx with frame := row.live} ∧ Weaker g p ctx := by
  obtain ⟨ctx,known,rest⟩ := Option.bind_eq_some.mp found
  obtain ⟨row,here,out⟩ := Option.bind_eq_some.mp rest
  cases Option.some.inj out
  obtain ⟨_,_,h,fits⟩ := ok pc row here
  cases Option.some.inj (known.symm.trans h)
  exact ⟨ctx,row,known,here,rfl,fits,.inr rfl⟩

private theorem annotated (value : upper pc = some ctx) (found : t pc = some row) :
    annotate upper t pc = some {ctx with frame := row.live} := by simp [annotate,value,found]

theorem Refines.finer (ok : Refines g code upper t) : Flow.Finer g code (annotate upper t) upper := by
  intro pc _ s hit
  obtain ⟨ctx,_,h,_,_,le⟩ := annotation ok hit
  exact ⟨ctx,h,le⟩

private theorem following (spec : Flow.Solution g code a) (found : a pc = some upper)
    (fits : Weaker g current upper) (fetch : code[pc]? = some ins) (edge : Next g pc current ins k v) :
    k < code.size ∧ Flow.Accepts g a k v := by
  obtain ⟨w,next,le⟩ := edge.weaker fits
  obtain ⟨inside,s,lookup,weak⟩ := spec.next _ _ _ found fetch _ _ next
  exact ⟨inside,s,lookup,le.trans weak⟩

theorem Under.next (spec : Flow.Solution g code upper) (at_ : upper pc = some p) (fit : Weaker g s p)
    (fetch : code[pc]? = some ins) (edge : Next g pc s ins k v) : Under g code upper k v.frame := by
  obtain ⟨bound,ctx,h,fits,_⟩ := following spec at_ fit fetch edge
  exact ⟨bound,ctx,h,fits⟩

theorem Issued.solution (built : Issued q c t) (nonempty : 0 < q.code.size) (spec : Flow.Solution g q.code upper)
    (layout : Check.Join.Aligned g c.slots) (sim : Simulates c g q.code upper) :
    Flow.Solution g q.code (annotate upper t) ∧ Flow.Finer g q.code (annotate upper t) upper := by
  obtain ⟨all,seed,first,closed⟩ := built.closed nonempty spec layout sim
  refine ⟨⟨?_,?_,?_⟩,all.finer⟩
  · intro pc hi s hit
    obtain ⟨p,_,ctx,_,_,fit⟩ := annotation all (by simpa using hit)
    exact Flow.scoped_of_weaker fit (spec.scope pc hi p (by simp [ctx]))
  · intro valid
    obtain ⟨p,h,_,vac⟩ := spec.entry valid
    obtain ⟨raw,at_,fit⟩ := closed.entry
    change Fits g seed raw.live at fit
    rw [sim.start _ first] at fit
    exact ⟨_,annotated h at_,fit,vac⟩
  intro pc value ins found fetch k recv edge
  obtain ⟨ctx,row,h,at_,rfl,fit⟩ := annotation all found
  obtain ⟨bound,u,slot,_,vac⟩ := following spec h fit fetch edge
  obtain ⟨xs,send⟩ := (built.recorded.checked pc row at_).sends
  obtain ⟨e,mem,rfl,le⟩ := (sim.step _ _ _ _ _ h fetch fit.1 send).back _ _ edge
  obtain ⟨raw,here,wider⟩ := closed.send at_ send mem
  exact ⟨bound,_,annotated slot here,le.trans wider,vac⟩

theorem Issued.principal (built : Issued q c t) (nonempty : 0 < q.code.size)
    (best : PrincipalAssignment (env p q.decl plan) q.code upper)
    (sim : Simulates c (env p q.decl plan) q.code upper) :
    PrincipalAssignment (env p q.decl plan) q.code (annotate upper t) := by
  obtain ⟨sol,better⟩ := built.solution nonempty best.1 built.aligned sim
  refine ⟨sol,fun other solution pc bound v hit => ?_⟩
  obtain ⟨x,h,weak⟩ := better _ bound _ hit
  obtain ⟨y,found,wider⟩ := best.2 _ solution pc bound x h
  exact ⟨y,found,weak.trans wider⟩

/-- The actual emitted masks have the precision quantified by the
    declarative rules whenever the source and allocated local steps
    correspond under one principal context. -/
theorem Issued.faithful (built : Issued q c t)
    (best : PrincipalAssignment (env p q.decl plan) q.code upper)
    (sim : Simulates c (env p q.decl plan) q.code upper)
    (inside : pc < q.code.size) (required : RequiredSite (env p q.decl plan) q.code pc) :
    FaithfulRow (env p q.decl plan) q pc := by
  have nonempty : 0 < q.code.size := by omega
  have real := built.principal nonempty best sim
  obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp (required _ real.1)
  apply (recorded_iff real inside found).mp
  have bounds := real.1.scope pc (List.mem_range.mpr inside) s (by simp [found])
  have all := (built.closed nonempty best.1 built.aligned sim).1
  obtain ⟨_,row,_,h,eq,_⟩ := annotation all found
  have bits : Masks q pc s.frame := by rw [eq]; exact built.masks inside h
  exact bits.recorded (by rw [bounds.1]; exact bounds.2)

end ViveProofs.Typing.Producer
