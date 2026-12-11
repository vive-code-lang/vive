-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallFrame
import Vive.Core.ReferenceFacts

/-! Argument preflight, byte-window projection and restoration. -/
namespace Vive.Core.Reference

theorem WindowSlice.within (slice : WindowSlice s w parent child) : ByteOrigin.Within parent child := by
  obtain ⟨_,_,_,_,hit⟩ := slice
  exact ByteView.window_within hit

def windowRead (s : Slots) (w : CallWindow) :=
  (w.position,readArg s w.start,readArg s w.count)

/-- Transport the gathered arguments through window preflight. The
    projection must commute with installing a narrowed byte view. -/
theorem prepare_map {s t : Slots} {args : List Nat} (project : Slots → Slots)
    (gather : gatherArgs t args = project (gatherArgs s args))
    (writes : ∀ (xs : Slots) j v, (project xs).set! j (some (.byteView v)) = project (xs.set! j (some (.byteView v))))
    (views : ∀ w ∈ a, readByteView s args[w.position]! = readByteView t args[w.position]!)
    (equal : a.map (windowRead s) = b.map (windowRead t)) :
    prepareCall t args b = (prepareCall s args a).map (Option.map (fun (vs,ps) => (project vs,ps))) := by
  have go (a b : List CallWindow) (inputs ps)
      (views : ∀ w ∈ a, readByteView s args[w.position]! = readByteView t args[w.position]!)
      (eq : a.map (windowRead s) = b.map (windowRead t)) :
      prepareWindows t args b (project inputs) ps =
        (prepareWindows s args a inputs ps).map (Option.map (fun (vs,ps) => (project vs,ps))) := by
    induction a generalizing b inputs ps with
    | nil => cases b <;> first | rfl | cases eq
    | cons w ws ih =>
      cases b with
      | nil => cases eq
      | cons v rest =>
        simp only [List.map_cons,List.cons.injEq,windowRead,Prod.mk.injEq] at eq
        obtain ⟨⟨place,start,count⟩,tail⟩ := eq
        obtain ⟨parent,more⟩ := List.forall_mem_cons.mp views
        rw [place] at parent
        simp only [prepareWindows,place,parent,start,count]
        cases readByteView t args[v.position]! <;> try rfl
        cases readArg t v.start <;> try rfl
        cases readArg t v.count <;> try rfl
        simp only [bind,Except.bind]
        split <;> first | rfl | exact (by rw [writes]; exact ih _ _ _ more tail)
  simp only [prepareCall,gather,go a b _ _ views equal]

/-- The call preflight observes the actuals, the selected parent views and
the two bounds of each window, in order. The caller's other slots are private. -/
theorem prepare_same {s t : Slots} {args : List Nat}
    (actuals : ∀ i ∈ args, s[i]! = t[i]!)
    (views : ∀ w ∈ a, readByteView s args[w.position]! = readByteView t args[w.position]!)
    (equal : a.map (windowRead s) = b.map (windowRead t)) :
    prepareCall s args a = prepareCall t args b := by
  have gather := congrArg List.toArray (List.map_congr_left actuals)
  rw [prepare_map id gather.symm (fun _ _ _ => rfl) views equal]
  cases prepareCall s args a with
  | error _ => rfl
  | ok x => cases x <;> rfl

/-- Changing the homes of window bounds preserves the entire call
    preflight when their reads agree, including the refusal and saved parents. -/
theorem prepare_congr (s : Slots) (args : List Nat)
    (equal : a.map (windowRead s) = b.map (windowRead s)) :
    prepareCall s args a = prepareCall s args b :=
  prepare_same (fun _ _ => rfl) (fun _ _ => rfl) equal

/-- A successful preflight writes child descriptors in source order and
    saves the corresponding parent descriptors in reverse order. -/
theorem prepare_regions (done : prepareCall s args windows = .ok (some (actual,parents)))
    (P : ByteRegion → Prop) (source : ∀ w ∈ windows, ∀ v, readByteView s args[w.position]! = .ok v → P v.region) :
    ∃ children, actual = restoreParents children (gatherArgs s args) ∧
      children.map Prod.fst = windows.map (·.position) ∧
      parents.map Prod.fst = (windows.map (·.position)).reverse ∧
      (∀ c ∈ children, P c.2.region) ∧ (∀ p ∈ parents, P p.2.region) := by
  have go (ws : List CallWindow) (slots : Slots) (saved : List (Nat × ByteView))
      (ran : prepareWindows s args ws slots saved = .ok (some (actual,parents)))
      (permitted : ∀ w ∈ ws, ∀ v, readByteView s args[w.position]! = .ok v → P v.region)
      (earlier : ∀ p ∈ saved, P p.2.region) :
      ∃ children, actual = restoreParents children slots ∧
        children.map Prod.fst = ws.map (·.position) ∧
        parents.map Prod.fst = (ws.map (·.position)).reverse ++ saved.map Prod.fst ∧
        (∀ c ∈ children, P c.2.region) ∧ (∀ p ∈ parents, P p.2.region) := by
    induction ws generalizing slots saved with
    | nil => cases ran; exact ⟨[],rfl,rfl,rfl,by simp,earlier⟩
    | cons w ws ih =>
      obtain ⟨v,child,read,slice,step⟩ := prepare_cons ran
      obtain ⟨head,rest⟩ := List.forall_mem_cons.mp permitted
      have parent := head _ read
      have enclosed := slice.within.region
      obtain ⟨children,applied,order,kept,inside,old⟩ :=
        ih _ _ step rest (List.forall_mem_cons.mpr ⟨parent,earlier⟩)
      exact ⟨(w.position,child) :: children,applied,by simp [order],by simpa [List.append_assoc] using kept,
        List.forall_mem_cons.mpr ⟨enclosed.symm ▸ parent,inside⟩,old⟩
  simpa only [List.map_nil,List.append_nil] using go windows _ [] done source (by simp)

theorem prepare_views (done : prepareCall s args windows = .ok (some (actual,parents))) :
    ∃ children, actual = restoreParents children (gatherArgs s args) ∧
      children.map Prod.fst = windows.map (·.position) ∧
      parents.map Prod.fst = (windows.map (·.position)).reverse := by
  obtain ⟨xs,typed,order,save,_⟩ := prepare_regions done (fun _ => True) (by intros; trivial)
  exact ⟨xs,typed,order,save⟩

theorem restoreParents_size (parents : List (Nat × ByteView)) (s : Slots) :
    (restoreParents parents s).size = s.size :=
  parents.foldlRecOn (motive := fun t : Slots => t.size = s.size) _ rfl fun _ size pair _ => by
    cases pair
    simpa [Array.set!_eq_setIfInBounds] using size

theorem restoreParents_slot {parents : List (Nat × ByteView)} {s : Slots} (inside : j < s.size)
    (prior : s[j]? = some v ∨ ∃ x, (j,x) ∈ parents)
    (agree : ∀ x, (j,x) ∈ parents → some (.byteView x) = v) :
    (restoreParents parents s)[j]? = some v := by
  induction parents generalizing s with
  | nil => simpa [restoreParents] using prior
  | cons p rest ih =>
    obtain ⟨k,x⟩ := p
    change (restoreParents rest (s.set! k (some (.byteView x))))[j]? = _
    apply ih (by simpa using inside) _ (fun a mem => agree a (List.mem_cons_of_mem _ mem))
    by_cases hit : k = j
    · subst k
      left
      simp [Array.set!_eq_setIfInBounds,inside,agree x (by simp)]
    · simpa [Array.set!_eq_setIfInBounds,hit,Ne.symm hit] using prior

/-- Restoring captured byte descriptors leaves every other returned slot intact. -/
theorem restoreParents_other (parents : List (Nat × ByteView)) (s : Slots)
    (outside : ∀ pair ∈ parents, pair.1 ≠ j) : (restoreParents parents s)[j]? = s[j]? := by
  induction parents generalizing s with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,view⟩ := p
    have different : i ≠ j := outside (i,view) (by simp)
    change (restoreParents tail (s.set! i (some (.byteView view))))[j]? = _
    rw [ih _ (fun p h => outside p (List.mem_cons_of_mem _ h))]
    simp [Array.set!_eq_setIfInBounds,different]

/-- Installing window descriptors cannot introduce a whole non-view value. -/
theorem restore_whole_source {v : Value} {j : Nat} (whole : ∀ view, v ≠ .byteView view)
    (live : (restoreParents parents s)[j]? = some (some v)) : s[j]? = some (some v) := by
  induction parents generalizing s with
  | nil => exact live
  | cons pair rest ih =>
    obtain ⟨i,b⟩ := pair
    have prev : (s.set! i (some (.byteView b)))[j]? = some (some v) := ih live
    by_cases same : i = j
    · subst i
      have bound : j < s.size := by simpa using (Array.getElem?_eq_some_iff.mp prev).1
      have eq : Value.byteView b = v := by simpa [bound] using prev
      exact (whole b eq.symm).elim
    · simpa [Array.set!_eq_setIfInBounds,same] using prev

/-- A plain actual keeps its complete value on entry and has no window
    parent to restore at its formal position. -/
theorem prepare_plain (done : prepareCall s args windows = .ok (some (actual,kept)))
    (plain : ∀ w ∈ windows, w.position ≠ j) :
    actual[j]? = (gatherArgs s args)[j]? ∧ ∀ pair ∈ kept, pair.1 ≠ j := by
  obtain ⟨children,eq,chosen,saved⟩ := prepare_views done
  have away : j ∉ windows.map (·.position) := by simpa using plain
  have outside (ps : List (Nat × ByteView)) (absent : j ∉ ps.map Prod.fst) : ∀ p ∈ ps, p.1 ≠ j :=
    fun p hit same => absent (List.mem_map.mpr ⟨p,hit,same⟩)
  rw [eq,restoreParents_other children _ (outside children (chosen.symm ▸ away))]
  exact ⟨rfl,outside kept (by rwa [saved,List.mem_reverse])⟩

theorem prepare_actual (done : prepareCall s args windows = .ok (some (actual,kept)))
    (plain : ∀ w ∈ windows, w.position ≠ j) (pos : args[j]? = some i) :
    actual[j]? = some s[i]! :=
  (prepare_plain done plain).1.trans (gatherArgs_slot pos)

theorem prepare_value (done : prepareCall s args windows = .ok (some (actual,kept)))
    (plain : ∀ w ∈ windows, w.position ≠ j) (pos : args[j]? = some i) :
    actual[j]! = s[i]! := by
  rw [CallInventory.value_eq_join,prepare_actual done plain pos]
  rfl

theorem prepare_entry {q : CheckedProc} (done : prepareCall s args windows = .ok (some (actual,kept)))
    (plain : ∀ w ∈ windows, w.position ≠ j) (pos : args[j]? = some i) :
    (entrySlots q actual)[j]? = some s[i]! := by
  rw [entrySlots_arg (by rw [prepare_size done]; exact (List.getElem?_eq_some_iff.mp pos).1),
    prepare_actual done plain pos]

/-- A whole value found among prepared arguments always comes from the indicated
    caller slot. Window projection cannot introduce another such value. -/
theorem prepare_whole_source {v : Value} {j : Nat} (done : prepareCall s args windows = .ok (some (actual, parents)))
    (whole : ∀ view, v ≠ .byteView view) (live : actual[j]? = some (some v)) :
    ∃ i, args[j]? = some i ∧ s[i]! = some v := by
  obtain ⟨_,eq,_,_⟩ := prepare_views done
  rw [eq] at live
  have original := restore_whole_source whole live
  have inside : j < args.length := by simpa using (Array.getElem?_eq_some_iff.mp original).1
  have pos := getElem?_pos args j inside
  rw [gatherArgs_slot pos] at original
  exact ⟨_,pos,Option.some.inj original⟩

private def ViewsFrom (source : Option Value) (entry : Option (Option Value)) : Prop :=
  ∀ child, entry = some (some (.byteView child)) →
    ∃ parent, source = some (.byteView parent) ∧ ByteOrigin.Within parent child

/-- All projections read the original caller, even when an argument position repeats. -/
private theorem projected_actual {slots : Slots} {args : List Nat} {i j : Nat}
    (arg : args[j]? = some i) (windows : List CallWindow) :
    ∀ {initial parents actual kept}, prepareWindows slots args windows initial parents = .ok (some (actual,kept)) →
    (initial[j]? = some slots[i]! ∨ ∃ v, (j,v) ∈ parents) →
    (∀ v, (j,v) ∈ parents → some (.byteView v) = slots[i]!) →
    ViewsFrom slots[i]! initial[j]? →
    ((actual[j]? = some slots[i]! ∨ ∃ v, (j,v) ∈ kept) ∧
      ∀ v, (j,v) ∈ kept → some (.byteView v) = slots[i]!) ∧ ViewsFrom slots[i]! actual[j]? := by
  induction windows with
  | nil => intro _ _ _ _ done atSlot parents views; cases done; exact ⟨⟨atSlot,parents⟩,views⟩
  | cons w ws ih =>
    intro initial parents actual kept done atSlot saved views
    obtain ⟨parent,child,read,slice,step⟩ := prepare_cons done
    have original (same : w.position = j) : slots[i]! = some (.byteView parent) := by
      have atArg : args[w.position]! = i := by rw [same,List.getElem!_eq_getElem?_getD,arg]; rfl
      rw [atArg] at read
      exact readByteView_iff.mp read
    apply ih step
    · by_cases same : w.position = j
      · right; exact ⟨parent,by simp [same]⟩
      · rcases atSlot with eq | ⟨v,member⟩
        · left; simpa [Array.set!_eq_setIfInBounds,same] using eq
        · right; exact ⟨v,List.mem_cons_of_mem _ member⟩
    · intro v member
      rcases List.mem_cons.mp member with pair | member
      · obtain ⟨pos,view⟩ := Prod.mk.inj pair
        simpa [view] using (original pos.symm).symm
      · exact saved v member
    · intro seen live
      by_cases same : w.position = j
      · subst j
        have inside : w.position < initial.size := by
          simpa [Array.set!_eq_setIfInBounds] using (Array.getElem?_eq_some_iff.mp live).choose
        have agree : child = seen := by simpa [Array.set!_eq_setIfInBounds,inside] using live
        exact ⟨parent, original rfl, agree ▸ slice.within⟩
      · apply views seen
        simpa [Array.set!_eq_setIfInBounds,same] using live

private theorem projected_call (done : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) :
    ((actual[j]? = some s[i]! ∨ ∃ v, (j,v) ∈ parents) ∧ ∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]!) ∧
    ViewsFrom s[i]! actual[j]? := by
  have original := gatherArgs_slot (s := s) arg
  apply projected_actual arg windows done (Or.inl original) (by simp)
  intro child live
  exact ⟨child, Option.some.inj (original.symm.trans live), .refl child⟩

theorem prepare_projection (done : prepareCall s args windows = .ok (some (actual,parents)))
    (pair : (i,j) ∈ args.zipIdx) :
    (actual[j]? = some s[i]! ∨ ∃ v, (j,v) ∈ parents) ∧ ∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]! :=
  (projected_call done (List.mem_zipIdx_iff_getElem?.mp pair)).1

theorem restore_plain_value (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (plain : ∀ w ∈ windows, w.position ≠ j) (returned : Slots) :
    (restoreParents parents returned)[j]! = returned[j]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,restoreParents_other _ _ (prepare_plain prepared plain).2]

/-- The saved parent overrides anything the worker returns in a window slot. -/
theorem restore_window_slot (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (window : w ∈ windows) (arg : args[w.position]? = some i) (inside : w.position < returned.size) :
    (restoreParents parents returned)[w.position]? = some s[i]! := by
  obtain ⟨_,_,_,saved⟩ := prepare_views prepared
  have captured : w.position ∈ parents.map Prod.fst := by
    rw [saved,List.mem_reverse]
    exact List.mem_map_of_mem window
  obtain ⟨⟨j,v⟩,found,rfl⟩ := List.mem_map.mp captured
  exact restoreParents_slot inside (.inr ⟨v,found⟩) (prepare_projection prepared (List.mem_zipIdx_iff_getElem?.mpr arg)).2

theorem restore_window (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (window : w ∈ windows) (arg : args[w.position]? = some i) (inside : w.position < returned.size) :
    (restoreParents parents returned)[w.position]! = s[i]! := by
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,restore_window_slot prepared window arg inside]
  rfl

/-- A worker need only preserve whole arguments. Window positions recover
    their original descriptors on both ordinary returns. -/
theorem restore_retained (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) (inside : j < returned.size)
    (held : (∀ w ∈ windows, w.position ≠ j) → returned[j]! = actual[j]!) :
    (restoreParents parents returned)[j]! = s[i]! := by
  by_cases window : j ∈ windows.map (·.position)
  · obtain ⟨w,here,rfl⟩ := List.mem_map.mp window
    exact restore_window prepared here arg inside
  · have plain : ∀ w ∈ windows, w.position ≠ j := by simpa using window
    rw [restore_plain_value prepared plain,held plain,prepare_value prepared plain arg]

theorem restore_input {s actual returned : Slots} {i j : Nat}
    (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) (kept : returned[j]? = actual[j]?) :
    (restoreParents parents returned)[j]! = s[i]! := by
  have bound : j < actual.size := by rw [prepare_size prepared]; exact (List.getElem?_eq_some_iff.mp arg).1
  have inside : j < returned.size := (Array.getElem?_eq_some_iff.mp (kept.trans (getElem?_pos actual j bound))).1
  apply restore_retained prepared arg inside
  intro _
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,kept]

theorem restore_formal {s actual returned : Slots} {i j : Nat}
    (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) (kept : returned[j]? = (entrySlots callee actual)[j]?) :
    (restoreParents parents returned)[j]! = s[i]! := by
  apply restore_input prepared arg
  have bound : j < actual.size := by rw [prepare_size prepared]; exact (List.getElem?_eq_some_iff.mp arg).1
  rw [kept,entrySlots_arg bound]

/-- A successful call prepares a whole non-byte-view argument without replacing
    its value. This still holds when other formals narrow or repeat byte views. -/
theorem prepare_whole (prepared : prepareCall s args windows = .ok (some (actual, parents)))
    (position : args[j]? = some i) (held : s[i]! = some v)
    (whole : ∀ view, v ≠ .byteView view) :
    (entrySlots callee actual)[j]? = some (some v) ∧ ∀ view, (j,view) ∉ parents := by
  obtain ⟨projected,original⟩ := (projected_call prepared position).1
  have uncaptured : ∀ view, (j,view) ∉ parents := by
    intro view member
    have eq := original view member
    rw [held] at eq
    exact whole view (Option.some.inj eq).symm
  refine ⟨?_, uncaptured⟩
  have inside : j < actual.size := by
    rw [prepare_size prepared]
    exact (List.getElem?_eq_some_iff.mp position).1
  rw [entrySlots_arg inside]
  rcases projected with unchanged | ⟨view, saved⟩
  · simpa [held] using unchanged
  · exact False.elim (uncaptured view saved)

/-- A live byte argument in the actual callee frame belongs to the caller's original
    region and cannot address bytes before or past that caller's view. -/
theorem prepare_byte_view {s actual : Slots} {args : List Nat} {windows : List CallWindow}
    {parents : List (Nat × ByteView)} {i j : Nat} {child : ByteView} (done : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) (live : actual[j]? = some (some (.byteView child))) :
    ∃ parent, s[i]! = some (.byteView parent) ∧ ByteOrigin.Within parent child :=
  (projected_call done arg).2 child live

def WindowInputs (slots : Slots) (xs : List Nat) (w : CallWindow) : Prop :=
  w.position < xs.length ∧ ∃ v i n, readByteView slots xs[w.position]! = .ok v ∧
    readArg slots w.start = .ok i ∧ readArg slots w.count = .ok n

theorem preparedInputs (ran : prepareCall s xs ws = .ok (some (actual,parents)))
    (bounds : ∀ w ∈ ws, w.position < xs.length) : ∀ w ∈ ws, WindowInputs s xs w := by
  suffices go : ∀ (ws : List CallWindow) (work : Slots) saved,
      prepareWindows s xs ws work saved = .ok (some (actual,parents)) →
      (∀ w ∈ ws, w.position < xs.length) → ∀ w ∈ ws, WindowInputs s xs w from go ws _ [] ran bounds
  intro windows
  induction windows with
  | nil => simp
  | cons first rest ih =>
    intro work saved step bound
    obtain ⟨_,_,view,⟨_,_,start,length,_⟩,more⟩ := prepare_cons step
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp bound
    exact List.forall_mem_cons.mpr ⟨⟨here,_,_,_,view,start,length⟩,ih _ _ more later⟩

theorem prepare_fits (ws : List CallWindow)
    (fits : ∀ w ∈ ws, ∃ v a b, readByteView s xs[w.position]! = .ok v ∧
      readArg s w.start = .ok a ∧ readArg s w.count = .ok b ∧ a.toNat + b.toNat ≤ v.length) :
    ∃ values parents, prepareCall s xs ws = .ok (some (values,parents)) := by
  have go (windows : List CallWindow) (included : ∀ w ∈ windows, w ∈ ws) (slots parents) :
      ∃ values retained, prepareWindows s xs windows slots parents = .ok (some (values,retained)) := by
    induction windows generalizing slots parents with
    | nil => exact ⟨_,_,rfl⟩
    | cons w ws ih =>
      obtain ⟨v,a,b,view,first,n,cover⟩ := fits w (included w (.head _))
      simp only [prepareWindows,view,first,n,bind,Except.bind,ByteView.window,
        Nat.not_lt_of_ge cover,↓reduceIte]
      exact ih (fun w h => included w (.tail _ h)) _ _
  exact go ws (fun _ h => h) _ _

/-- Well-typed operands always have a preflight outcome. A successful
    preflight returns exactly the selected views of the untouched caller. -/
theorem prepare_exact (ws : List CallWindow) (ready : ∀ w ∈ ws, WindowInputs s xs w)
    (unique : (ws.map (·.position)).Nodup) :
    prepareCall s xs ws = .ok none ∨ ∃ args kept, prepareCall s xs ws = .ok (some (args,kept)) ∧
      ∀ w ∈ ws, ∃ v child, s[xs[w.position]!]! = some (.byteView v) ∧
        args[w.position]! = some (.byteView child) ∧ WindowSlice s w v child := by
  have go (windows : List CallWindow) (input : Slots) (parents : List (Nat × ByteView))
      (valid : ∀ w ∈ windows, WindowInputs s xs w) (size : input.size = xs.length)
      (separate : (windows.map (·.position)).Nodup) :
      prepareWindows s xs windows input parents = .ok none ∨
        ∃ args kept, prepareWindows s xs windows input parents = .ok (some (args,kept)) ∧
        (∀ w ∈ windows, ∃ v child, s[xs[w.position]!]! = some (.byteView v) ∧
          args[w.position]! = some (.byteView child) ∧ WindowSlice s w v child) ∧
        ∀ j ∉ windows.map (·.position), args[j]! = input[j]! := by
    induction windows generalizing input parents with
    | nil => exact .inr ⟨_,_,rfl,by simp,by simp⟩
    | cons w ws ih =>
      obtain ⟨inside,v,i,n,view,start,count⟩ := valid w List.mem_cons_self
      have room : w.position < input.size := size.symm ▸ inside
      obtain ⟨only,apart⟩ := List.nodup_cons.mp separate
      simp only [prepareWindows,view,start,count,bind,Except.bind]
      cases narrowed : v.window i.toNat n.toNat with
      | none => exact .inl rfl
      | some child =>
        let updated := input.set! w.position (some (.byteView child))
        rcases ih updated ((w.position,v) :: parents) (fun x hit => valid x (.tail _ hit))
          (by simp [updated,Array.set!_eq_setIfInBounds,size]) apart with refused|⟨args,kept,done,all,other⟩
        · exact .inl refused
        refine .inr ⟨args,kept,done,?_,?_⟩
        · intro x hit
          rcases List.mem_cons.mp hit with eq|member
          · subst x
            refine ⟨v,child,readByteView_iff.mp view,?_,i,n,start,count,narrowed⟩
            rw [other w.position only]
            simp [updated,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,room]
          · exact all x member
        · intro j different
          simp only [List.map_cons,List.mem_cons,not_or] at different
          rw [other j different.2]
          simp [updated,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Ne.symm different.1]
  rcases go ws (gatherArgs s xs) [] ready (by simp) unique with no|⟨_,_,yes,all,_⟩
  · exact .inl no
  · exact .inr ⟨_,_,yes,all⟩

/-- Even if several windows name the same position, its final descriptor
    has the length of one successful request. Other positions are unchanged. -/
theorem prepared_extent (done : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) :
    ((∀ w ∈ windows, w.position ≠ j) ∧ actual[j]? = some s[i]!) ∨
    ∃ w ∈ windows, ∃ child count, w.position = j ∧ readArg s w.count = .ok count ∧
      actual[j]? = some (some (.byteView child)) ∧ child.length = count.toNat := by
  have locate (ws : List CallWindow) (before : Slots) (saved : List (Nat × ByteView))
      (inside : j < before.size)
      (ran : prepareWindows s args ws before saved = .ok (some (actual,parents))) :
      ((∀ w ∈ ws, w.position ≠ j) ∧ actual[j]? = before[j]?) ∨
      ∃ w ∈ ws, ∃ child count, w.position = j ∧ readArg s w.count = .ok count ∧
        actual[j]? = some (some (.byteView child)) ∧ child.length = count.toNat := by
    induction ws generalizing before saved with
    | nil => cases ran; exact .inl ⟨by simp,rfl⟩
    | cons w rest ih =>
      obtain ⟨v,child,_,⟨start,count,_,read,fit⟩,more⟩ := prepare_cons ran
      rcases ih _ _ (by simpa [Array.set!_eq_setIfInBounds] using inside) more with
        ⟨plain,endAt⟩ | ⟨other,mem,found⟩
      · by_cases same : w.position = j
        · refine .inr ⟨w,by simp,child,count,same,read,?_,?_⟩
          · simpa [same,Array.set!_eq_setIfInBounds,inside] using endAt
          · unfold ByteView.window at fit
            split at fit <;> cases fit; rfl
        · exact .inl ⟨List.forall_mem_cons.mpr ⟨same,plain⟩,by simpa [Array.set!_eq_setIfInBounds,same] using endAt⟩
      · exact .inr ⟨other,.tail _ mem,found⟩
  have inside : j < (gatherArgs s args).size := by
    simpa using (List.getElem?_eq_some_iff.mp arg).1
  simpa only [gatherArgs_slot arg] using locate windows _ [] inside done

end Vive.Core.Reference
