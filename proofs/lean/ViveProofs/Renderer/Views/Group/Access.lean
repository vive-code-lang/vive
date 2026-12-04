-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.States
import Vive.Core.Native.BoundsProof

/-! An omitted octet guard is justified at every visit, including
    in a recursive helper. The suspended frames supply a path from
    the selected export to this invocation with its actual windows. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group Optimizer
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {pc : Nat} {policy : RunPolicy}
variable {shown : Option (ViewC.Projection.Body cfg f)}
variable (cur : Current im notes policy scope m f start pc s c loc shown)
variable (stack : Stack im notes policy scope m f start ks ls)

include stack in
theorem arrival (fits : Compatible p grant) : ∃ initial, Provider.Arrival p policy grant im.proc initial f.proc start := by
  induction stack with
  | root form => rw [form.proc]; exact ⟨_,.root⟩
  | push b site _ before prep _ form ih =>
    rw [form.proc]
    obtain ⟨initial,arrived⟩ := ih
    exact ⟨initial,.called arrived (before.history.transport fits) .current site prep (source _)⟩

include cur in
private theorem shape : start.size = f.proc.decl.slots.length := by
  obtain ⟨args,ins,eq⟩ := cur.received
  simp [eq,entrySlots,Proc.slots,ins.arity]

private theorem byteStorage (h : readByteView s slot = .ok view) : Elision.Storage s slot .bytes view.length := by
  obtain ⟨v,live,ok⟩ := Result.bind_ok h
  cases v <;> try contradiction
  cases Except.ok.inj ok
  exact .bytes live

private theorem incoming {first q : CheckedProc} (ctx : Extents p root) (found : p.findProc? root = some first)
    (saved : Provider.Arrival p policy (Staged p) first init q start)
    (path : StagedPath p policy q start pc s)
    (used : ((ctx.incoming.rows.getD q.decl.name []).lookup slot) = some n)
    (view_ : readByteView s slot = .ok view) : n ≤ view.length := by
  have used_ : p.procs.find? (·.decl.name == root) = some first := by simpa using found
  have name : first.decl.name = root := by simpa using List.find?_some used_
  have kept := InputPlan.retained_at ctx.held ctx.preserves.agree
  obtain ⟨claims,valid⟩ := ctx.incoming.checked
  rw [valid,ctx.root.trans name.symm] at used
  rw [← Loops.Incoming.bytes_length view_]
  exact Loops.Incoming.valid_provider kept (by rwa [name]) saved path used

private theorem someFact {opt : Option α} (h : opt.any test_) : ∃ x, opt = some x ∧ test_ x := by
  cases opt <;> simp_all

variable (plan : AccessPlan p root f.proc)

/-- Recover the position of a selected access from the invocation
    path and the original frame width. This also applies to mixed
    workers that constructed the incoming descriptor from an object. -/
theorem positionOnPath {first q : CheckedProc} (plan : AccessPlan p root q) (found : p.findProc? root = some first)
    (saved : Provider.Arrival p policy (Staged p) first init q start)
    (path : StagedPath p policy q start pc s) (size : start.size = q.decl.slots.length)
    (hit : plan.position pc op) : Positioned s op := by
  intro i idx width v x addr seen read
  simp only [AccessPlan.position,addr,Option.any_some,Bool.or_eq_true,Bool.and_eq_true] at hit
  have memory_ := byteStorage seen
  rcases hit with ((incoming_ | ⟨same,local_⟩) | gap) | grouped
  · obtain ⟨low,used,cap⟩ := someFact incoming_
    obtain ⟨top,bound_,ok⟩ := someFact cap
    have large := incoming plan.context.get found saved path used seen
    have small := plan.stored.get.upper_on_visit path.toRaw bound_ read
    exact Nat.le_trans (Nat.add_le_add_right small width) (Nat.le_trans (of_decide_eq_true ok) large)
  · simp only [Elision.sameAddress,addr,Option.any_some,decide_eq_true_eq] at same
    obtain ⟨proof,fit⟩ := plan.localSites.get.checked _ _ local_ same
    have kept := InputPlan.retained_at plan.context.get.held plan.context.get.preserves.agree
    exact proof.safe_at (proof.supplied ⟨kept,Elision.Frames.authorized⟩ path (Nat.le_of_eq size.symm)) fit read memory_.extent
  · have length := memory_.length
    cases idx with
    | lit k =>
      cases read
      simpa [GapPlan.values,GapPlan.extent,length,Except.toOption] using
        plan.gaps.get.gap_on_visit path.toRaw (show plan.gaps.get.proveGap pc (.extent i) .zero (x.toNat + width) = true from gap)
    | reg j =>
      simpa [GapPlan.values,Range.seen read,GapPlan.extent,length,Except.toOption] using
        plan.gaps.get.gap_on_visit path.toRaw (show plan.gaps.get.proveGap pc (.extent i) (.word j) width = true from gap)
  · cases idx with
    | lit k => contradiction
    | reg j =>
      obtain ⟨field,_,valid⟩ := List.any_eq_true.mp grouped
      have bound := field.bound_on_visit size path.toRaw valid read
      simpa [memory_.header rfl] using bound

include cur stack in
theorem positioned (hit : f.position plan pc loc op) : Positioned s op := by
  rcases Bool.or_eq_true_iff.mp hit with hit | h
  rotate_left
  · intro i idx width v x addr seen read
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,bound⟩ := cur.ordinals.reached cur.live h addr read
    simpa [(byteStorage seen).extent] using bound
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · obtain ⟨_,saved⟩ := arrival (grant := Staged p) stack (fun _ _ _ _ h => h)
    exact positionOnPath plan im.found saved cur.history (shape cur) h
  intro i idx width v x addr seen read
  simp only [addr,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
  let ranges := plan.ranges.get
  have pass (ok : ranges.guards.all (f.under loc).contains) : ranges.guardsHold start := by
    intro test_ listed
    have member : test_ ∈ f.under loc := List.contains_iff_mem.mp (List.all_eq_true.mp ok test_ listed)
    exact of_decide_eq_true (List.all_eq_true.mp cur.gates test_ member)
  have inside := ranges.reference_bound pass cur.history.toRaw h.2 read
  have size : Range.extent s i = v.length := by
    obtain ⟨w,live,ok⟩ := Result.bind_ok seen
    cases w <;> try contradiction
    cases Except.ok.inj ok
    simp [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,live,Except.toOption]
  rw [h.1,←size]
  exact inside

theorem narrowOnPath {q : CheckedProc} (plan : AccessPlan p root q) (path : StagedPath p policy q start pc s)
    (hit : plan.fits pc op) : Narrow s op := by
  unfold Narrow
  split
  · intro v read
    obtain ⟨_,seen,ok⟩ := someFact hit
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (plan.stored.get.upper_on_visit path.toRaw seen read) (of_decide_eq_true ok))
  · trivial

include cur in
theorem narrow (hit : plan.fits pc op) : Narrow s op := narrowOnPath plan cur.history hit

variable (exact_ : Current im notes policy scope m f start pc s c loc)
include exact_ stack in
theorem guarded (h : permitted f plan pc loc op y n cond_ t) (ran : runOp policy s m op = .ok effect) :
    Follows (.byte cond_ t) f.worker.vars m c y n effect (some ⟨f.worker.params.length,f.worker.vars⟩) :=
  testedByte exact_.storage h.1 h.2.1 h.2.2.1 (fun omitted => positioned exact_ stack plan (h.2.2.2.1 omitted))
    (fun omitted => narrow exact_ plan (h.2.2.2.2 omitted)) ran

end ViveProofs.Renderer.Views.Group
