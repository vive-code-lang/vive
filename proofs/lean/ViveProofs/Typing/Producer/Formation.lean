-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Join.Writes
import ViveProofs.Typing.Producer.Linked
import ViveProofs.Typing.Producer.Visited
import ViveProofs.Typing.Producer.Reach
import ViveProofs.Typing.Producer.WindowPlan

/-! Declaration and instruction issuance establish the merge hypotheses
    at entry and at each destination. The remaining policy and window
    premises identify outcomes across the two control-flow analyses. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing Vive.Analysis
open Check (MergeableFrame)
open Vacancies (PrincipalFacts)

instance : Decidable (FramePolicy p q plan) := by unfold FramePolicy; infer_instance

abbrev Linked (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan) :=
  FramePolicy p q plan ∧ WindowPlan (env p q.decl plan) q.code

instance : Decidable (Linked p q plan) := by unfold Linked; infer_instance

def FormedBody (p : Checked) (q : CheckedProc) (plan : CallFrame.Plan := {}) :=
  Linked p q plan ∧ AggregateBody (env p q.decl plan) q.code

theorem FormedBody.any (f : FormedBody p q) (mem : q ∈ p.procs) (valid : CallFrame.validates p plan) : FormedBody p q plan := by
  obtain ⟨⟨policy,windows⟩,fields⟩ := f
  refine ⟨⟨?_,windows⟩,?_⟩
  · rcases policy with old | known
    · rw [supported_empty] at old
      exact .inl (old.more Supply.Includes.empty)
    right
    apply Tables.matching
    intro pc name ts args ws y n i j side active site used pair
    have no := known.get (side:=side) active site used pair
    have requested : CallFrame.formal (name,j,side) ∈ CallFrame.demands q.code := Tables.forwarded used site pair
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro claim
      rw [no] at claim
      simp at claim
    intro yes
    exact Std.HashSet.mem_iff_contains.mp ((CallFrame.infer_iff mem requested).mpr ⟨plan,valid,Std.HashSet.mem_iff_contains.mpr yes⟩)
  have same : localRegistry (env p q.decl {}) = localRegistry (env p q.decl plan) := rfl
  simp only [AggregateBody,same] at fields
  exact fields

instance : Decidable (FormedBody p q plan) := by unfold FormedBody; infer_instance

theorem FormedBody.aggregate {pc : Nat} (h : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (op_ : q.code[pc]? = some (.step op y n)) : AggregateSite (env p q.decl plan) op :=
  h.2.site op_ (sent.resolved (links.operands plan))

private theorem home_mergeable (s : Slot) :
    Check.Mergeable (Admission.home s) n v ↔ Check.Mergeable s n v := by
  unfold Admission.home Admission.unpool
  split <;> constructor <;> intro h <;> exact ⟨h.bound,h.forget,h.projected⟩

theorem Issued.form_iff (made : Issued q c t) : MergeableFrame (env p q.decl plan).slots f ↔ MergeableFrame c.slots f := by
  have size := (made.aligned (p:=p) (plan:=plan)).width
  have place (i : Nat) : Admission.home (env p q.decl plan).slots[i]! = Admission.home c.slots[i]! := by
    simpa [env,made.slots,getElem!_def] using Admission.layout_home made.layout i
  have same (i : Nat) : Check.Mergeable (env p q.decl plan).slots[i]! c.slots.size f[i]! ↔
      Check.Mergeable c.slots[i]! c.slots.size f[i]! := by
    rw [←home_mergeable,place,home_mergeable]
  simp only [MergeableFrame,size,same]

abbrev Facts := Flat.AtPC VacantSuffix.Fact

structure Formed (g : Env) (code : Array Instr) (facts : Facts) (pc : Nat) (f : Frame) : Prop where
  bound : pc < code.size
  active : (facts pc).isSome
  legal : MergeableFrame g.slots f
  sources : Residence.Tracked g code pc f

theorem Formed.width (h : Formed g code facts pc f) : f.size = g.slots.size := h.legal.1

theorem FormedBody.ready (ok : FormedBody p q plan) (valid : Formed (env p q.decl plan) q.code facts pc f)
    (fetch : q.code[pc]? = some (.step op y n)) : Check.Flow.Retirement.Ready (env p q.decl plan) f op :=
  ok.1.2.ready valid.sources fetch

theorem Issued.discipline (made : Issued q c t) :
    let g := env p q.decl plan
    Discipline g c.slots (Formed g q.code facts) := by
  let g := env p q.decl plan
  have slot := made.aligned (p:=p) (plan:=plan)
  refine ⟨Fits.refl,Formed.width,?_⟩
  intro pc a b u left right hit
  have l := made.form_iff.mp left.legal
  have r := made.form_iff.mp right.legal
  obtain ⟨yes,no,_⟩ := Check.joinLive_principal l r hit
  exact ⟨⟨left.bound,left.active,made.form_iff.mpr (l.weaken yes),left.sources.join right.sources slot.width.symm l.1 hit⟩,slot.typed_le l.1 yes,slot.typed_le r.1 no⟩

def view (facts : Facts) (pc : Nat) (f : Frame) : Point := ⟨f,(facts pc).join⟩

theorem Formed.view (h : Formed g code facts pc f) : facts pc = some (Producer.view facts pc f).vacancy := by
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h.active
  simp [Producer.view,hv]

private def point (pc : Nat) (pt : Point) : Flow.AtPC := fun k => if pc = k then some pt else none

private theorem current (hit : point pc pt j = some st) : pc = j ∧ pt = st := by
  unfold point at hit
  split at hit <;> first | exact ⟨by assumption,Option.some.inj hit⟩ | contradiction

private theorem FormedBody.here (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts) (valid : Formed (env p q.decl plan) q.code facts pc f) :
    Agreement c (env p q.decl plan) q.code (point pc (view facts pc f)) := by
  constructor
  · intro s hit; exact sent.start links.origins hit
  · intro k s op r y n at_ raw map
    obtain ⟨rfl,rfl⟩ := current at_
    exact links.frame_policy sent ok.1.1 best valid.view r raw map
  intro k s op r y n row held a b at_ raw map fit ran
  obtain ⟨rfl,rfl⟩ := current at_
  exact links.action sent r raw map (ok.aggregate sent links map) _ row
    ((ok.ready valid map).narrow fit) fit.1 ran

theorem next_fact (best : PrincipalFacts g code facts) (at_ : facts pc = some pt.vacancy)
    (fetch : code[pc]? = some ins) (next : Next g pc pt ins k out) :
    k < code.size ∧ Flat.Accepts facts k out.vacancy := by
  obtain ⟨v,move,fit⟩ := Vacancies.to_fact fetch next (.inr rfl)
  obtain ⟨bound,holds⟩ := best.1.next _ _ at_ _ _ move
  exact ⟨bound,holds.of_fits fit⟩

theorem FormedBody.follows (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts)
    (valid : Formed (env p q.decl plan) q.code facts pc f) (at_ : q.code[pc]? = some ins) :
    Follows (env p q.decl plan) (Formed (env p q.decl plan) q.code facts) pc (view facts pc f) ins := by
  intro k out next
  obtain ⟨bound,_,active,_⟩ := next_fact best valid.view at_ next
  refine ⟨bound,by simp [active],?_,valid.sources.next valid.width at_ next⟩
  cases next with
  | jump | preflight => exact valid.legal
  | success | refusal =>
    exact (links.produces sent at_).run ((ok.ready valid at_).formed valid.legal)

theorem FormedBody.sendingWith (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts)
    (valid : Formed (env p q.decl plan) q.code facts pc row.live)
    (at_ : q.code[pc]? = some ins) (issue : Check.Flow.Issues c pc row xs) :
    ∀ good, Discipline (env p q.decl plan) c.slots good rel → Follows (env p q.decl plan) good pc (view facts pc row.live) ins →
      Sending (env p q.decl plan) good pc (view facts pc row.live) ins xs rel := by
  intro good order next
  have label : point pc (view facts pc row.live) pc = some (view facts pc row.live) := by simp [point]
  exact (ok.here sent links best valid).sending order sent.graph label at_ (Fits.refl valid.width) issue next

theorem FormedBody.sending (ok : FormedBody p q plan) (sent : Issued q c t) (links : Links p q c)
    (best : PrincipalFacts (env p q.decl plan) q.code facts)
    (valid : Formed (env p q.decl plan) q.code facts pc row.live)
    (at_ : q.code[pc]? = some ins) (issue : Check.Flow.Issues c pc row xs) :
    Sending (env p q.decl plan) (Formed (env p q.decl plan) q.code facts) pc (view facts pc row.live) ins xs :=
  ok.sendingWith sent links best valid at_ issue _ sent.discipline (ok.follows sent links best valid at_)

end ViveProofs.Typing.Producer
