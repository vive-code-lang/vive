-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallFrame
import Vive.Core.ReferenceFacts

/-! Argument preflight, byte-window projection and restoration. -/
namespace Vive.Core.Reference

theorem WindowSlice.within (slice : WindowSlice s w parent child) (units : w.stride ≤ n) :
    ByteOrigin.Within (ByteOrigin.extent parent n) (ByteOrigin.extent child n) := by
  obtain ⟨i,k,_,_,hit⟩ := slice
  unfold ByteView.window at hit
  split at hit
  · contradiction
  rename_i fits
  have room := Nat.mul_le_mul_right n (Nat.le_of_not_gt fits)
  have advance := Nat.mul_le_mul_left i.toNat units
  rw [Nat.add_mul] at room
  cases hit
  refine ⟨rfl,?_,?_⟩
  · simp only [ByteOrigin.extent]; split <;> omega
  · simp only [ByteOrigin.extent_length]
    simp only [ByteOrigin.extent]; split <;> omega

def windowRead (s : Slots) (w : CallWindow) :=
  (w.position,readArg s w.start,readArg s w.count,w.stride)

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
        obtain ⟨⟨place,start,count,width⟩,tail⟩ := eq
        obtain ⟨parent,more⟩ := List.forall_mem_cons.mp views
        rw [place] at parent
        simp only [prepareWindows,place,parent,start,count,width]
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
      have enclosed : child.region = v.region := (slice.within (Nat.le_refl _)).region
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

/-- Even when actual positions repeat, the final descriptor comes
    from a single request against the untouched caller. -/
private def Issued (s : Slots) (i j : Nat) (ws : List CallWindow) (child : Option (Option Value)) :=
  ∃ w ∈ ws, ∃ v x, w.position = j ∧ s[i]! = some (.byteView v) ∧
    child = some (some (.byteView x)) ∧ WindowSlice s w v x

private theorem projected_call (done : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) :
    (∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]!) ∧
    (((∀ w ∈ windows, w.position ≠ j) ∧ actual[j]? = some s[i]!) ∨ Issued s i j windows actual[j]?) := by
  have go (ws : List CallWindow) (before : Slots) saved (inside : j < before.size)
      (prior : ∀ v, (j,v) ∈ saved → some (.byteView v) = s[i]!)
      (ran : prepareWindows s args ws before saved = .ok (some (actual,parents))) :
      (∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]!) ∧
      (((∀ w ∈ ws, w.position ≠ j) ∧ actual[j]? = before[j]?) ∨ Issued s i j ws actual[j]?) := by
    induction ws generalizing before saved with
    | nil => cases ran; exact ⟨prior,.inl ⟨by simp,rfl⟩⟩
    | cons w ws ih =>
      obtain ⟨v,child,read,cut,more⟩ := prepare_cons ran
      have source (eq : w.position = j) : s[i]! = some (.byteView v) := by
        have original : args[w.position]! = i := by rw [eq,List.getElem!_eq_getElem?_getD,arg]; rfl
        exact original ▸ readByteView_iff.mp read
      have preserved v' (hit : (j,v') ∈ (w.position,v) :: saved) : some (.byteView v') = s[i]! := by
        rcases List.mem_cons.mp hit with pair | rest
        · obtain ⟨eq,rfl⟩ := Prod.mk.inj pair; exact (source eq.symm).symm
        · exact prior v' rest
      obtain ⟨same,last⟩ := ih _ _ (by simpa [Array.set!_eq_setIfInBounds] using inside) preserved more
      refine ⟨same,?_⟩
      rcases last with ⟨plain,untouched⟩ | ⟨other,mem,found⟩
      · by_cases pos : w.position = j
        · exact .inr ⟨w,by simp,_,child,pos,source pos,by simpa [pos,Array.set!_eq_setIfInBounds,inside] using untouched,cut⟩
        · exact .inl ⟨List.forall_mem_cons.mpr ⟨pos,plain⟩,by simpa [Array.set!_eq_setIfInBounds,pos] using untouched⟩
      · exact .inr ⟨other,.tail _ mem,found⟩
  have inside : j < (gatherArgs s args).size := by simpa using (List.getElem?_eq_some_iff.mp arg).1
  simpa only [gatherArgs_slot arg] using go windows _ [] inside (by simp) done

private theorem saved_window (done : prepareCall s args windows = .ok (some (actual,parents)))
    (hit : w ∈ windows) : ∃ v, (w.position,v) ∈ parents := by
  obtain ⟨_,_,_,saved⟩ := prepare_views done
  have member : w.position ∈ parents.map Prod.fst := by
    rw [saved,List.mem_reverse]; exact List.mem_map_of_mem hit
  obtain ⟨⟨_,v⟩,see,rfl⟩ := List.mem_map.mp member
  exact ⟨v,see⟩

theorem prepare_projection (done : prepareCall s args windows = .ok (some (actual,parents)))
    (pair : (i,j) ∈ args.zipIdx) :
    (actual[j]? = some s[i]! ∨ ∃ v, (j,v) ∈ parents) ∧ ∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]! := by
  obtain ⟨held,selected⟩ := projected_call done (List.mem_zipIdx_iff_getElem?.mp pair)
  refine ⟨?_,held⟩
  rcases selected with ⟨_,whole⟩ | ⟨w,included,_,_,rfl,_⟩
  · exact .inl whole
  · exact .inr (saved_window done included)

theorem restore_plain_value (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (plain : ∀ w ∈ windows, w.position ≠ j) (returned : Slots) :
    (restoreParents parents returned)[j]! = returned[j]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,restoreParents_other _ _ (prepare_plain prepared plain).2]

/-- The saved parent overrides anything the worker returns in a window slot. -/
theorem restore_window_slot (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (window : w ∈ windows) (arg : args[w.position]? = some i) (inside : w.position < returned.size) :
    (restoreParents parents returned)[w.position]? = some s[i]! := by
  exact restoreParents_slot inside (.inr (saved_window prepared window)) (projected_call prepared arg).1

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
  rcases (projected_call prepared position).2 with ⟨plain,_⟩ | ⟨_,_,x,_,_,view,_⟩
  · exact ⟨(prepare_entry prepared plain position).trans (congrArg some held),
      fun _ hit => (prepare_plain prepared plain).2 _ hit rfl⟩
  · exact (whole x (Option.some.inj (held.symm.trans view))).elim

/-- The physical footprint of any live projected argument is inside
    its parent when each cut advances by at most the descriptor width. -/
theorem prepare_byte_view {s actual : Slots} {args : List Nat} {windows : List CallWindow}
    {parents : List (Nat × ByteView)} {i j : Nat} {child : ByteView} (done : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) (live : actual[j]? = some (some (.byteView child)))
    (units : ∀ w ∈ windows, w.position = j → w.stride ≤ n) :
    ∃ parent, s[i]! = some (.byteView parent) ∧ ByteOrigin.Within (ByteOrigin.extent parent n) (ByteOrigin.extent child n) := by
  rcases (projected_call done arg).2 with ⟨_,whole⟩ | ⟨w,hit,v,_,pos,held,seen,slice⟩
  · exact ⟨child,Option.some.inj (whole.symm.trans live),.refl _⟩
  cases live.symm.trans seen
  exact ⟨v,held,slice.within (units w hit pos)⟩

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
  have total (todo : List CallWindow) (values saved) (ok : ∀ w ∈ todo, WindowInputs s xs w) :
      ∃ result, prepareWindows s xs todo values saved = .ok result := by
    induction todo generalizing values saved with
    | nil => exact ⟨_,rfl⟩
    | cons w ws ih =>
      obtain ⟨⟨_,v,i,n,view,start,count⟩,later⟩ := List.forall_mem_cons.mp ok
      simp only [prepareWindows,view,start,count,bind,Except.bind]
      split <;> first | exact ⟨_,rfl⟩ | exact ih _ _ later
  obtain ⟨_ | ⟨actual,kept⟩,done⟩ := total ws (gatherArgs s xs) [] ready
  · exact .inl done
  refine .inr ⟨actual,kept,done,?_⟩
  intro w member
  have at_ : xs[w.position]? = some xs[w.position]! := by simp [(ready w member).1]
  rcases (projected_call done at_).2 with ⟨plain,_⟩ | ⟨v,hit,_,_,pos,parent,child,slice⟩
  · exact (plain w member rfl).elim
  have same : v = w := by
    clear ready total done
    induction ws with
    | nil => simp at hit
    | cons a rest ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp hit with rfl | found <;> rcases List.mem_cons.mp member with rfl | seen
      · rfl
      · exact (fresh (List.mem_map.mpr ⟨w,seen,pos.symm⟩)).elim
      · exact (fresh (List.mem_map.mpr ⟨v,found,pos⟩)).elim
      · exact ih tail seen found
  exact ⟨_,_,parent,by rw [CallInventory.value_eq_join,child]; rfl,same ▸ slice⟩

/-- Even if several windows name the same position, its final descriptor
    has the length of one successful request. Other positions are unchanged. -/
theorem prepared_extent (done : prepareCall s args windows = .ok (some (actual,parents)))
    (arg : args[j]? = some i) :
    ((∀ w ∈ windows, w.position ≠ j) ∧ actual[j]? = some s[i]!) ∨
    ∃ w ∈ windows, ∃ child count, w.position = j ∧ readArg s w.count = .ok count ∧
      actual[j]? = some (some (.byteView child)) ∧ child.length = count.toNat := by
  rcases (projected_call done arg).2 with plain | ⟨w,member,_,child,pos,_,slot,_,count,_,read,fit⟩
  · exact .inl plain
  refine .inr ⟨w,member,child,count,pos,read,slot,?_⟩
  unfold ByteView.window at fit
  split at fit <;> cases fit; rfl

end Vive.Core.Reference
