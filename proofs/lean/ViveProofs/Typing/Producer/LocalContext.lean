-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Context
import ViveProofs.Typing.Producer.Canonical

/-! The caller's instruction rules depend only on the local slot
    layout and the formal declaration named at that call. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open KeyLower (unhide)

private theorem focused_shape (g : Env) (op : Op) : Shape (focus g op) op = Shape g op := by
  unfold Shape
  split <;> try rfl
  rename_i n ts args ws
  simp only [focus,name?,Option.bind]
  cases g.callee n <;> simp [Found]
  rfl

private theorem focused_operands (g : Env) (op : Op) : HasOperands (focus g op) op = HasOperands g op := by
  unfold HasOperands
  rw [focused_shape]
  rfl

theorem Context.operands (c : Context g h code) (active : ProcFlow.Visited code pc)
    (fetch : code[pc]? = some (.step op y n)) : HasOperands g op = HasOperands h op := by
  rw [←focused_operands,c.focus active fetch,focused_operands]

theorem Context.resolved (c : Context g h code) (active : ProcFlow.Visited code pc)
    (fetch : code[pc]? = some (.step op y n)) : Check.OperandScope.Resolved g op = Check.OperandScope.Resolved h op := by
  simp only [Check.OperandScope.Resolved,Check.OperandScope.Deferred,c.operands active fetch,c.slots]

private theorem focused_obligations (g : Env) (op : Op) : Obligations (focus g op) f op = Obligations g f op := by
  unfold Obligations
  split <;> try rfl
  rename_i n ts args ws
  simp only [focus,name?,Option.bind]
  cases g.callee n <;> simp [Found]
  rfl

private theorem focused_reads (g : Env) (op : Op) :
    Reads (focus g op) (retire (focus g op) f op) op = Reads g (retire g f op) op := by
  unfold Reads
  rw [focused_obligations]
  rfl

private theorem empty_focus (c : Context g h code) : focus g .choice = focus h .choice := by
  simp only [focus,name?,Option.bind,Option.any,c.caller,c.slots,c.plan,c.records]

theorem Context.returns (c : Context g h code) : Returns g f ok = Returns h f ok := by
  change Returns (Producer.focus g .choice) f ok = Returns (Producer.focus h .choice) f ok
  rw [empty_focus c]

theorem Context.contract (c : Context g h code) (ok : SiteContract g code cfg rows)
    (seen : ∀ pc, Check.Flow.Reaches cfg pc → ProcFlow.Visited code pc) : SiteContract h code cfg rows := by
  constructor
  · rw [←c.slots,←c.entry]; exact ok.initial
  · intro pc op y n active hit
    simpa only [Check.Produces,c.slots,c.effects active hit] using ok.writes active hit
  · intro pc op y n active hit
    rw [←c.resolved active hit]
    exact ok.resolved active hit
  · intro pc op y n hit
    simpa only [Check.OperandScope.Immediate,Env.ty,Env.slot,c.slots,c.records] using ok.immediate hit
  · intro pc op y n reached hit
    rw [←c.operands (seen pc reached) hit]
    exact ok.operands reached hit
  intro pc row side reached hit
  rw [←c.returns]
  exact ok.returns reached hit

private theorem focused_header (g : Env) (op : Op) : CalleeSignature (focus g op) op = CalleeSignature g op := by
  unfold CalleeSignature
  split <;> try rfl
  rename_i n ts args ws
  simp only [focus,name?,Option.bind]
  cases g.callee n <;> simp
  rfl

private theorem focused_uses (g : Env) (op : Op) : usedBy (focus g op) op = usedBy g op := by
  unfold usedBy
  split <;> try rfl
  rename_i n ts args ws
  simp only [focus,name?,Option.bind]
  cases g.callee n <;> rfl

private theorem focused_permits (g : Env) (op : Op) : positionPermit (focus g op) op = positionPermit g op := by
  have copy : NoScopedCopies (focus g op) op = NoScopedCopies g op := by
    unfold NoScopedCopies; rw [focused_uses]; rfl
  simp only [positionPermit,focused_header,copy]

theorem Context.instruction (c : Context g h code) (active : ProcFlow.Visited code pc) (fetch : code[pc]? = some ins) (ok : Local g pt ins) :
    Local h pt ins := by
  cases ok
  case fault => exact .fault
  case jump => exact .jump
  case ret post =>
    apply Local.ret
    rw [←c.returns]
    exact post
  case step operands_ read valid =>
    rw [c.operands active fetch] at operands_
    rw [←focused_reads,c.focus active fetch,focused_reads] at read
    exact .step operands_ read (by simpa only [Retirable,c.windows] using valid)

private theorem Context.unlocked (c : Context g h code) :
    Residence.unlocked g code = Residence.unlocked h code := by
  funext pc i
  simp only [Residence.unlocked,Residence.clear,Env.ty,Env.slot,c.slots,c.reaching]

private theorem Context.predicates (c : Context g h code) :
    Residence.predicates g code = Residence.predicates h code := by
  have eq : Residence.unclaimed g code = Residence.unclaimed h code := by
    funext pc i
    simp only [Residence.unclaimed,Residence.clear,Env.slot,c.slots,c.reaching]
  simp only [Residence.predicates,Residence.live,c.reaching,c.unlocked,eq]

private theorem Context.tracking (c : Context g h code) : Tracking g code = Tracking h code := by
  simp only [Tracking,WindowIndex,c.slots,c.predicates]

private theorem Context.placement (c : Context g h code) (t : Residence.Table) :
    Placement g t code = Placement h t code := by
  have slot : g.slot = h.slot := by funext i; simp only [Env.slot,c.slots]
  have same := congrArg Proc.slots c.caller
  change g.caller.slots = h.caller.slots at same
  have origin : g.roots = h.roots := by funext i; simp only [Env.roots,slot,same]
  have places_ : partitioned g = partitioned h := by
    funext op
    unfold partitioned
    split <;> first | rfl | rw [slot]
  have site (locs pc ins) : placeAt locs g t pc ins = placeAt locs h t pc ins := by
    cases ins <;> simp only [placeAt,places_,c.slots]
  simp only [Placement,NoPlaces,DescriptorHomes,PlaceSites,site,Env.ty,origin,slot,c.slots]

private theorem Context.homes (c : Context g h a.code) (same : unhide a = unhide b) : Homes g a = Homes h b := by
  have frame := congrArg CheckedProc.code same
  have graph := congrArg CheckedProc.graph same
  change a.code = b.code at frame
  change a.graph = b.graph at graph
  simp only [Homes,Placed,←frame,←graph,c.predicates,c.placement]

private theorem Context.inspectedBody {plan : CallFrame.Plan} (c : Context (env p a.decl plan) (env q b.decl plan) a.code)
    (same : unhide a = unhide b) (carry : FramePolicy p a plan → FramePolicy q b plan) (ok : InspectedBody p a plan) : InspectedBody q b plan := by
  obtain ⟨form,window,orig⟩ := ok
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  rw [c.homes same] at orig
  refine ⟨carry form,?_,orig⟩
  rwa [c.tracking,code] at window

theorem Context.inspectable {plan : CallFrame.Plan} (c : Context (env p a.decl plan) (env q b.decl plan) a.code)
    (same : unhide a = unhide b) (carry : FramePolicy p a plan → FramePolicy q b plan) (ok : Inspectable p a plan) : Inspectable q b plan := by
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  refine ⟨c.inspectedBody same carry ok.1,code ▸ c.aggregates ok.2.1,?_,?_⟩
  · simpa only [Protects,Env.ty,Env.slot,c.slots] using ok.2.2.1
  intro pc op y n active hit
  rw [←code] at active hit
  rw [←focused_permits,←c.focus active hit,focused_permits]
  exact ok.2.2.2 _ _ _ _ active hit

private theorem Context.localAt (c : Context g h a.code) (same : unhide a = unhide b)
    (seen : Grounded a.code labels) (sites : LocalAt g a labels) : LocalAt h b labels := by
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  intro pc pt ins hit fetch
  have raw := code ▸ fetch
  exact c.instruction (seen (Array.getElem?_eq_some_iff.mp raw).1 hit) raw (sites _ _ _ hit raw)

theorem Context.locallyTyped (c : Context g h a.code) (same : unhide a = unhide b)
    (ok : LocallyTyped g a) : LocallyTyped h b := by
  obtain ⟨t,rows,sites⟩ := ok
  exact ⟨t,c.report same rows,c.localAt same (grounded rows.principal) sites⟩

theorem Context.recognized (c : Context g h a.code) (same : unhide a = unhide b)
    (ok : Recognized g a) : Recognized h b := by
  obtain ⟨t,run,rows,sites⟩ := ok
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  refine ⟨t,?_,c.report same rows,c.localAt same (grounded rows.principal) sites⟩
  rw [←code]
  exact c.table run rows.principal

end ViveProofs.Typing.Producer
