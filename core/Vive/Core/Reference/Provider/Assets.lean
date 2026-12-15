-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Ownership
import Vive.Core.Reference.Interleaving.Objects
import Vive.Core.Reference.FrameOccupancy.Execution

namespace Vive.Core.Reference.Provider
open FrameOccupancy Ownership

private theorem equal_sum (n : Nat) (f g : Nat → Nat) (same : ∀ j < n, f j = g j) :
    weight f (List.range n) = weight g (List.range n) :=
  congrArg List.sum (List.map_congr_left fun j member => same j (List.mem_range.mp member))

/-- Only the selected position can change in either table. -/
theorem delta (n i : Nat) (f g : Nat → Nat) (inside : i < n)
    (others : ∀ j < n, j ≠ i → f j = g j) :
    weight f (List.range n) + g i = weight g (List.range n) + f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ,weight.append,weight.cons,weight.nil,Nat.add_zero]
    by_cases last : i = n
    · subst i
      rw [equal_sum n f g (fun j hit => others j (by omega) (by omega))]
      omega
    · have head := ih (by omega) (fun j hit => others j (by omega))
      rw [others n (by omega) (Ne.symm last)]
      omega

private theorem at_indices (a : Asset) (s : Slots) :
    a.frame s = weight (fun i => a.slot s[i]!) (List.range s.size) := by
  unfold Asset.frame weight
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro j left right
  have bound : j < s.size := by simpa using left
  simp [getElem!_pos s j bound]

theorem equal_frames (a : Asset) {before after : Slots} (size : before.size = after.size)
    (same : ∀ j < before.size, a.slot before[j]! = a.slot after[j]!) :
    a.frame before = a.frame after := by
  rw [at_indices,at_indices,← size]
  exact equal_sum _ _ _ same

theorem one_formal (a : Asset) {before after : Slots} (size : before.size = after.size) (inside : i < before.size)
    (same : ∀ j < before.size, j ≠ i → a.slot before[j]! = a.slot after[j]!) :
    a.frame before + a.slot after[i]! = a.frame after + a.slot before[i]! := by
  rw [at_indices,at_indices,← size]
  exact delta _ _ _ _ inside same

private theorem no_assets (a : Asset) (data : stored records t v)
    (light : disposable records (.data (Composition.layout records t)) = true) : a.value v = 0 :=
  omitted a (args := #[]) (v := some v) (fact := .data _) ⟨_,rfl,data⟩ light

/-- Retained descriptors never change. Scalar and other structurally
    disposable values carry no allocated capacity or owned identity. -/
def neutral (records : List Record) (d : Proc) (s : Slot) : Prop :=
  Foreign.Retained d s ∨ disposable records (.data (Composition.layout records s.ty)) = true

instance (records d s) : Decidable (neutral records d s) := by
  unfold neutral Foreign.Retained
  rw [or_comm]
  infer_instance

private theorem empty_input {j : Nat} (a : Asset) (inputs : Composition.Inputs records d args)
    (formal : d.args[j]? = some s) (light : disposable records (.data (Composition.layout records s.ty)) = true) :
    a.slot args[j]! = 0 := by
  have present : args[j]!.isSome = s.live := by
    simpa only [CallInventory.value_eq_join] using inputs.present _ _ formal
  cases live : s.live
  · have vacant : args[j]! = none := by
      cases val : args[j]! <;> simp_all
    simp [vacant]
  · obtain ⟨v,hit,shape⟩ := inputs.stored _ _ formal live
    rw [hit,Asset.some]
    exact no_assets a shape light

theorem Contract.neutral_slot {j : Nat} (host : Contract (stored records) d args m out)
    (inputs : Composition.Inputs records d args) (formal : d.args[j]? = some s)
    (known : neutral records d s) (a : Asset) : a.slot args[j]! = a.slot out.slots[j]! := by
  obtain ⟨stage,written,same⟩ := host.frame
  rw [same]
  rcases known with retained | light
  · simp [commit_at formal,retained.1,retained.onExit]
  · have empty := empty_input a inputs formal light
    cases after : d.liveOnExit out.ok s
    · simp [commit_at formal,after,empty]
    cases live : s.live
    · obtain ⟨v,hit,shape⟩ := written.output (inputs := args) formal live after
      rw [hit,Asset.some,empty]
      exact (no_assets a shape light).symm
    · simp [commit_at formal,live,after]

def selfContained (records : List Record) (d : Proc) :=
  direct d && d.callback.isNone && d.args.all (fun slot => decide (neutral records d slot))

/-- In this profile the host may only change scoped bytes and
    resource-free values. No external stock assumption is needed. -/
theorem Contract.balanced (host : Contract (stored records) d args m out)
    (inputs : Composition.Inputs records d args) (safe : selfContained records d = true) :
    Ownership.Step args m out := by
  have writes := host.edits.confined.frame
  have size : args.size = out.slots.size := by
    obtain ⟨_,_,staged⟩ := host.frame
    simp [inputs.arity,staged,commit]
  have same (a : Asset) : a.frame args = a.frame out.slots := by
    apply equal_frames a size
    intro j hit
    rw [inputs.arity] at hit
    have keep := List.all_eq_true.mp (Bool.and_eq_true_iff.mp safe).2 d.args[j] (List.getElem_mem hit)
    exact host.neutral_slot inputs (getElem?_pos d.args j hit) (of_decide_eq_true keep) a
  unfold Ownership.Step Balance
  rw [writes]
  refine ⟨Nat.le_refl _, fun a => ?_⟩
  dsimp only
  rw [same a]
  cases a <;> rfl

/-- Current holds the live places after a synchronous provider returns.
    Only admitted, resource-free writable objects can differ from entry. -/
structure LiveEdits (records : List Record) (d : Proc) (entry current : Slots) : Prop where
  incoming : Incoming records d entry current
  allowed : ∀ (i : Nat) s, d.args[i]? = some s → entry[i]! ≠ current[i]! →
    Foreign.checkedParam d s records = .ok (.objectEdit s.ty) ∧
      disposable records (.data (Composition.layout records s.ty)) = true

private theorem LiveEdits.equal_assets {entry current : Slots} (h : LiveEdits records d entry current)
    (inputs : Composition.Inputs records d entry) (a : Asset) :
    a.frame entry = a.frame current := by
  apply equal_frames a (inputs.arity.trans h.incoming.typed.arity.symm)
  intro j hit
  by_cases same : entry[j]! = current[j]!
  · rw [same]
  rw [inputs.arity] at hit
  have formal := getElem?_pos d.args j hit
  obtain ⟨_,light⟩ := h.allowed j _ formal same
  rw [empty_input a inputs formal light, empty_input a h.incoming.typed formal light]

/-- A typed loan lends only the member bytes of the selected objects.
    The view length counts elements. Alignment gaps and padding stay put. -/
def objectWrites (records : List Record) (d : Proc) (args : Slots) : Interleaving.Addresses :=
  fun region pos => ∃ (j i : Nat) (view : ByteView) (s : Slot) (elem : Ty) (shape : ObjectShape),
    d.args[j]? = some s ∧ s.ty = .view true elem ∧
    Foreign.checkedParam d s records = .ok (.objectView elem) ∧
    ObjectShape.ofType records elem = .ok shape ∧
    args[j]! = some (.byteView view) ∧ view.external ∧ view.region = region ∧ i < view.length ∧
    Interleaving.Objects.MemberByte pos shape (view.start + i * shape.layout.size)

/-- A checked write of one typed element satisfies the direct provider's
    footprint, including for a clipped, padded or nested product. -/
theorem objectWrites.store {records : List Record} {d : Proc} {j i : Nat}
    (slot : d.args[j]? = some s) (ty : s.ty = .view true elem)
    (admitted : Foreign.checkedParam d s records = .ok (.objectView elem))
    (repr : ObjectShape.ofType records elem = .ok shape)
    (source : (args : Slots)[j]! = some (.byteView v))
    (external : v.external) (index : i < v.length)
    (fits : Interleaving.Objects.fits records shape (Composition.layout records elem))
    (typed : stored records elem value) :
    let data := writeObject shape m.regions[v.region]! (v.start + i * shape.layout.size) value
    Interleaving.Confined (objectWrites records d args) m
      {m with regions := v.region.set m.regions data} := by
  apply Interleaving.replaceBytes v (Backing.object_extent _ _ _ _)
  intro pos miss
  apply Interleaving.Objects.untouched typed fits
  exact fun hit => miss ⟨j,i,v,s,elem,shape,slot,ty,admitted,repr,source,external,rfl,index,hit⟩

theorem LiveEdits.keeps_view {i : Nat} {entry current : Slots} (h : LiveEdits records d entry current)
    (direct : d.nativeLeaf = some (.external symbol)) (slot : d.args[i]? = some s)
    (typed : s.ty = .view true elem) (admitted : Foreign.checkedParam d s records = .ok (.objectView elem)) :
    (commit d current staged ok)[i]! = entry[i]! := by
  obtain ⟨_,_,held,_⟩ := (Foreign.direct_view direct typed).mp admitted
  rw [commit_at slot,if_pos (held.onExit ok),if_pos held.1]
  apply Classical.byContradiction; intro different
  have := (h.allowed i s slot (Ne.symm different)).1
  rw [admitted] at this
  cases this

/-- Stage fresh outputs against the live frame after provider edits, for
    either status. Byte descriptors retain the original loan. -/
theorem accountedViews
    (host : ∀ name callee leaf, Machine.findProc p name = .ok callee → callee.decl.nativeLeaf = some leaf →
      ∀ args m state out final, oracle leaf args m state out final →
        Composition.Inputs p.records callee.decl args →
        selfContained p.records callee.decl = true ∧ ∃ current updated, LiveEdits p.records callee.decl args current ∧
          Interleaving.Confined (objectWrites p.records callee.decl args) m updated ∧
          Contract (stored p.records) callee.decl current updated out) :
    Ownership.Accounted p oracle := by
  constructor
  · intro name callee leaf found native args m state out final observed inputs
    obtain ⟨profile,_,_,edits,writes,response⟩ := host _ _ _ found native _ _ _ _ _ observed inputs
    have abi := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp profile).1).1
    obtain ⟨_,written,frame⟩ := response.frame
    rw [frame]
    exact written.ownership abi edits.incoming
  · intro name callee leaf found native args m state out final observed inputs _
    obtain ⟨profile,_,_,edits,writes,response⟩ := host _ _ _ found native _ _ _ _ _ observed inputs
    apply Balance.trans _ (response.balanced edits.incoming.typed profile)
    unfold Balance
    rw [writes.frame]
    refine ⟨Nat.le_refl _, fun a => ?_⟩
    dsimp only
    rw [edits.equal_assets inputs]
    cases a <;> rfl

theorem accountedEdits
    (host : ∀ name callee leaf, Machine.findProc p name = .ok callee → callee.decl.nativeLeaf = some leaf →
      ∀ args m state out final, oracle leaf args m state out final →
        Composition.Inputs p.records callee.decl args →
        selfContained p.records callee.decl = true ∧ ∃ current, LiveEdits p.records callee.decl args current ∧
          Contract (stored p.records) callee.decl current m out) :
    Ownership.Accounted p oracle := by
  apply accountedViews
  intro name callee leaf found native args m state out final observed inputs
  obtain ⟨profile,current,edits,response⟩ := host _ _ _ found native _ _ _ _ _ observed inputs
  exact ⟨profile,current,m,edits,.refl,response⟩

/-- Direct calls whose changed values carry no assets can use ordinary
    ownership accounting. Unrelated or unsupported leaves need never
    respond. The obligation refers only to typed occurrences. -/
theorem accounted
    (host : ∀ name callee leaf, Machine.findProc p name = .ok callee → callee.decl.nativeLeaf = some leaf →
      ∀ args m state out final, oracle leaf args m state out final →
        Composition.Inputs p.records callee.decl args →
        selfContained p.records callee.decl = true ∧ Contract (stored p.records) callee.decl args m out) :
    Ownership.Accounted p oracle := by
  apply accountedEdits
  intro name callee leaf found native args m state out final observed inputs
  obtain ⟨profile,response⟩ := host _ _ _ found native _ _ _ _ _ observed inputs
  exact ⟨profile,args,⟨.start inputs,fun _ _ _ diff => (diff rfl).elim⟩,response⟩

end Vive.Core.Reference.Provider
