-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Arguments
import Vive.Core.Reference.Typing.Operands
import Vive.Core.Reference.FrameOccupancy.Ready
import Vive.Core.Disposal.Specialization

/-! The application judgment uses a declaration-order list of actuals.
    Preflight observes each window's bounds and original descriptor in
    the caller's frame before the transfer. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Inputs WordOperand WindowsReady)

variable {resources : Resources}

variable {i j : Nat} {slot : Slot} {xs : List Nat} {ws : List CallWindow}

private theorem zipped {xs : List α} {ys : List β} (hx : xs[j]? = some x) (hy : ys[j]? = some y) :
    (xs.zip ys)[j]? = some (x,y) := by
  obtain ⟨left, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨right, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  rw [getElem?_pos (xs.zip ys) j (by rw [List.length_zip]; omega), List.getElem_zip]

theorem actual_type (app : Application g d ts xs ws) (actual : xs[j]? = some i) (formal : d.args[j]? = some slot) :
    let ty := slot.ty.subst (d.params.zip ts)
    (g.ty i = ty ∨ (g.ty i).sharedView? = some ty) ∧
      (j ∈ ws.map (·.position) → ty.isByteView) := by
  obtain ⟨_, _, _, _, _, _, types, _⟩ := app
  have pair : ((i,slot),j) ∈ (xs.zip d.args).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (zipped actual formal)
  have ok := types _ (List.mem_map_of_mem pair)
  refine ⟨ok.1, fun mem => ok.2 ?_⟩
  change (ws.find? (·.position == j)).isSome = true
  simpa using mem

theorem actual_layout (app : Application g d [] xs ws) (actual : xs[j]? = some i) (formal : d.args[j]? = some slot) :
    layout rs (g.ty i) = layout rs slot.ty ∧ (g.ty i).isBorrowed = slot.ty.isBorrowed := by
  have relation := (actual_type app actual formal).1
  simp only [List.zip_nil_right, Disposal.subst_empty] at relation
  rcases relation with eq | shared
  · simp [eq]
  rcases Ty.sharedView_cases shared with ⟨left,right⟩ | ⟨_,left,right⟩ <;>
    rw [left,right] <;> exact ⟨rfl,rfl⟩

theorem actual_live (target : g.callee name = some d)
    (reads : Reads g f (.call name ts xs ws)) (actual : xs[j]? = some i) (formal : d.args[j]? = some slot) :
    Holds f i slot.live := by
  obtain ⟨_, found, args⟩ := reads.2.2.2
  cases Option.some.inj (target.symm.trans found)
  have pair : (i,slot) ∈ xs.zip d.args := List.mem_of_getElem? (i := j) (zipped actual formal)
  exact (args _ pair).1

theorem window_type (app : Application g d ts xs ws) (win : j ∈ ws.map (·.position)) :
    ∃ i slot, xs[j]? = some i ∧ d.args[j]? = some slot ∧ slot.live ∧
      (slot.ty.subst (d.params.zip ts)).isByteView ∧ (g.ty i).isByteView := by
  obtain ⟨w, hit, rfl⟩ := List.mem_map.mp win
  obtain ⟨a, formal, live, _⟩ := app.2.2.2.2.2.1 w hit
  have inside : w.position < xs.length := app.2.1.symm ▸ (List.getElem?_eq_some_iff.mp formal).1
  have actual := getElem?_pos xs w.position inside
  obtain ⟨rel, valid⟩ := actual_type app actual formal
  have byte := valid (List.mem_map_of_mem hit)
  refine ⟨_, a, actual, formal, live, byte, ?_⟩
  exact Ty.byteView_actual byte ((Ty.acceptsCallArg_iff _ _).mpr rel)

private def bounds (w : CallWindow) := registers w.count ++ registers w.start

private def recordWindow (w : CallWindow) : StateM Indices CallWindow := do
  return ⟨w.position, ← recordArg w.start, ← recordArg w.count⟩

private theorem window_regs (ws : List CallWindow) (s : Indices) :
    (ws.mapM recordWindow).run s = (ws, (s.1, ws.reverse.flatMap bounds ++ s.2)) := by
  induction ws generalizing s with
  | nil => rfl
  | cons x rest ih =>
    rw [List.mapM_cons]
    simp only [StateT.run_bind, StateT.run_pure, ih]
    simp [recordWindow, bounds, recordArg_run, StateT.run_bind, StateT.run_pure]

private theorem call_regs : (operands (.call name ts xs ws)).2 = ws.reverse.flatMap bounds := by
  rw [operands_eq]
  change ((do
      let slots ← xs.mapM (recordSlot .actual)
      let windows ← ws.mapM recordWindow
      pure (Op.call name ts slots windows) : StateM Indices Op).run ([], [])).2.2 = _
  simp [StateT.run_bind, StateT.run_pure, slots_run, window_regs]

theorem windows_ready (types : HasOperands g (.call name ts xs ws)) (reads : Reads g f (.call name ts xs ws)) :
    WindowsReady (row g f) xs ws := by
  obtain ⟨d, target, app⟩ := types.1
  have args := wordArgs types reads rfl
  rw [WordArgs, call_regs] at args
  refine ⟨app.2.2.2.1, fun w hit => ?_⟩
  obtain ⟨i, slot, actual, formal, live, _, byte⟩ := window_type app (List.mem_map_of_mem hit)
  have present := actual_live target reads actual formal
  rw [live] at present
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp actual
  refine ⟨inside, ?_, ?_, ?_⟩
  · rw [getElem!_pos xs w.position inside, live_fact present, byte_layout byte]
    exact .inr rfl
  · exact word_registers.mp (fun i mem => args i (List.mem_flatMap.mpr ⟨w, List.mem_reverse.mpr hit, List.mem_append_right _ mem⟩))
  · exact word_registers.mp (fun i mem => args i (List.mem_flatMap.mpr ⟨w, List.mem_reverse.mpr hit, List.mem_append_left _ mem⟩))

/-- Under declarative typing, the actual preflight returns either a
    checked window frame or an ordinary refusal. -/
theorem Realizes.prepares (st : Realizes g f s)
    (types : HasOperands g (.call name ts xs ws)) (reads : Reads g f (.call name ts xs ws)) :
    ∃ result, prepareCall s xs ws = .ok result :=
  (st.forget.facts (args := #[])).prepares (windows_ready types reads)


theorem Payload.cast (h : Payload rs ty b v) (eq : layout rs ty = layout rs t) : Payload rs t b v :=
  ⟨h.present, fun x seen => eq ▸ h.typed x seen⟩

private theorem Realizes.gather (st : Realizes g f s) (app : Application g d [] xs ws)
    (target : g.callee name = some d) (reads : Reads g f (.call name [] xs ws)) :
    Parameters g.records d Slot.live (xs.map fun i => s[i]!).toArray := by
  intro j a formal
  have inside : j < xs.length := app.2.1.symm ▸ (List.getElem?_eq_some_iff.mp formal).1
  have actual := getElem?_pos xs j inside
  have old := st.payload (actual_live target reads actual formal)
  have typed := old.cast (actual_layout app actual formal).1
  rw [getElem!_pos _ j (by simpa using inside)]
  simpa using typed

theorem Realizes.windowRegions (st : Realizes g f s) (app : Application g d ts xs ws) :
    ∀ w ∈ ws, ∀ parent, readByteView s xs[w.position]! = .ok parent → Resources.bytes parent.region := by
  intro w hit parent read
  obtain ⟨i, slot, actual, _, _, _, byte⟩ := window_type app (List.mem_map_of_mem hit)
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp actual
  rw [getElem!_pos xs w.position inside] at read
  exact st.byteRegion (byte_layout byte) read

theorem Parameters.views (h : Parameters rs d live values) (views : List (Nat × ByteView))
    (regions : ∀ pair ∈ views, Resources.bytes pair.2.region)
    (allowed : ∀ j ∈ views.map Prod.fst, ∀ a, d.args[j]? = some a → live a = true ∧ a.ty.isByteView) :
    Parameters rs d live (restoreParents views values) := by
  induction views generalizing values with
  | nil => exact h
  | cons v rest ih =>
    obtain ⟨j, view⟩ := v
    obtain ⟨region, rest⟩ := List.forall_mem_cons.mp regions
    refine ih (values := values.set! j (some (.byteView view))) ?_ rest (fun i mem => allowed i (.tail _ mem))
    intro i a hit
    by_cases same : j = i
    · subst i
      obtain ⟨active, bytes⟩ := allowed j (.head _) a hit
      by_cases valid : j < values.size
      · simp only [CallInventory.value_eq_join, Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds_self_of_lt valid, Option.join, active]
        exact .live (by rw [byte_layout bytes]; exact .bytes region)
      · simpa [Array.set!_eq_setIfInBounds, Array.setIfInBounds, valid] using h j a hit
    · simpa [CallInventory.value_eq_join, Array.set!_eq_setIfInBounds, same] using h i a hit

theorem window_formal (app : Application g d [] xs ws)
    (win : j ∈ ws.map (·.position)) (formal : d.args[j]? = some a) : a.live ∧ a.ty.isByteView := by
  obtain ⟨_, _, _, atArg, live, bytes, _⟩ := window_type app win
  cases Option.some.inj (atArg.symm.trans formal)
  exact ⟨live, by simpa [Disposal.subst_empty] using bytes⟩

/-- Every successful preflight on a concrete call passes a complete,
    correctly typed input frame to the resolved procedure. -/
theorem Realizes.arguments (st : Realizes g f s) (app : Application g d [] xs ws)
    (target : g.callee name = some d) (reads : Reads g f (.call name [] xs ws))
    (preflight : prepareCall s xs ws = .ok (some (values, parents))) : Inputs g.records d values := by
  apply Parameters.inputs _ ((prepare_size preflight).trans app.2.1)
  obtain ⟨windows, values_, positions, _, regions, _⟩ := prepare_regions preflight _ (st.windowRegions app)
  rw [values_]
  apply (st.gather app target reads).views windows regions
  rw [positions]
  exact fun _ win _ slot => window_formal app win slot

end Vive.Core.Reference.Typed
