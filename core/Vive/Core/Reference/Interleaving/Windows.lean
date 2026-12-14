-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Prelude
import Vive.Core.Reference.WindowSeparation

/-! From caller permissions and checked window operands to worker backing. -/
namespace Vive.Core.Reference.Interleaving.Entry

def window (ws : List CallWindow) (j : Nat) := ws.find? (fun w => w.position == j)

private structure Request where
  slot : Nat
  position : Nat
  cut : Option CallWindow

private def requests (xs : List Nat) (ws : List CallWindow) : List Request :=
  xs.mapIdx fun i a => ⟨a,i,window ws i⟩

private theorem requested (i : Fin xs.length) : Request.mk xs[i] i (window ws i) ∈ requests xs ws :=
  List.mem_mapIdx.mpr ⟨i,i.isLt,rfl⟩

private def Reborrow (caller : Proc) (row : Shapes) (callee : Proc) (args : List Request) : Prop :=
  ∀ a ∈ args, Hosted.editable callee a.position → Hosted.editable caller a.slot ∧ 0 < strides row a.slot ∧
    ∀ b ∈ args, a.position ≠ b.position → a.slot = b.slot → windowsApart a.cut b.cut = true

private instance (d row f args) : Decidable (Reborrow d row f args) := by unfold Reborrow; infer_instance

/-- Compare repeated actuals after resolving their preflight cuts once. -/
def Windowed (caller : Proc) (row : Shapes) (callee : Proc) (xs : List Nat) (ws : List CallWindow) : Prop :=
  (ws.map (·.position)).Nodup ∧ xs.length = callee.args.length ∧
  (∀ w ∈ ws, w.position < xs.length ∧ row[xs[w.position]!]!.origin?.isSome = true ∧
    word row w.start = true ∧ word row w.count = true ∧ w.stride = strides row xs[w.position]!) ∧
  Reborrow caller row callee (requests xs ws)

instance (d row f xs ws) : Decidable (Windowed d row f xs ws) := by unfold Windowed; infer_instance

theorem Windowed.editable (ok : Windowed d row f xs ws) (i : Fin xs.length) (write : Hosted.editable f i) :
    Hosted.editable d xs[i] :=
  (ok.2.2.2 _ (requested i) write).1

theorem Windowed.units (ok : Windowed d row f xs ws) (j : Fin xs.length)
    (hit : w ∈ ws) (at_ : w.position = j.val) : w.stride = strides row xs[j] := by
  simpa [at_,j.isLt] using (ok.2.2.1 w hit).2.2.2.2

private theorem Windowed.advance (ok : Windowed d row f xs ws) (j : Fin xs.length)
    (w : CallWindow) (hit : window ws j.val = some w) : w.stride = strides row xs[j] :=
  ok.units j (List.mem_of_find?_eq_some hit) (by simpa using List.find?_some hit)

private theorem enclosed (r : Portion s parent child win) (units : ∀ w, win = some w → w.stride = n) :
    ByteOrigin.Within (extent n parent) (extent n child) := by
  simpa only [extent] using
    r.within (n := max 1 n) (fun w hit => (units w hit) ▸ Nat.le_max_right 1 n)

/-- Preflight contributes one common frame for its selected windows.
    Whole arguments retain the same bounds and permissions. -/
def issued (o : Frames) (f : Origin) (ws : List CallWindow) : Frames :=
  o ++ if ws.isEmpty then [] else [f]

def nextFrame (n : Nat) (ws : List CallWindow) := if ws.isEmpty then n else n+1

theorem issued_length : (issued o f ws).length = nextFrame o.length ws := by
  simp only [issued,nextFrame]; split <;> simp

theorem issued_grows : o <+: issued o f ws := List.prefix_append ..

/-- On either return, each projected argument restores its complete
    parent descriptor before the caller receives the helper's results. -/
private def parentsAt (row : Shapes) (xs : List Nat) (ws : List CallWindow) (out : Shapes) :=
  ws.foldr (fun w r => r.set! w.position row[xs[w.position]!]!) out

def resumed (row : Shapes) (xs : List Nat) (ws : List CallWindow) (out : Shapes) :=
  restoreArgs (Shape.slots.clear row xs) xs (parentsAt row xs ws out)

theorem Fit.resume (before : Fit o row s) (after : Fit o out returned)
    (ran : prepareCall s xs ws = .ok (some (args,kept))) :
    Fit o (resumed row xs ws out) (restoreArgs (moveArgs s xs) xs (restoreParents kept returned)) := by
  have restore (ws : List CallWindow) (values parents)
      (done : prepareWindows s xs ws values parents = .ok (some (args,kept))) :
      ∃ cells, restoreParents kept returned = restoreParents parents cells ∧ Fit o (parentsAt row xs ws out) cells := by
    induction ws generalizing values parents with
    | nil => cases done; exact ⟨returned,rfl,after⟩
    | cons w ws ih =>
      obtain ⟨v,child,read,_,next⟩ := prepare_cons done
      obtain ⟨cells,kept,fit⟩ := ih _ _ next
      obtain ⟨raw,slot,typed⟩ := Result.bind_ok read
      cases raw <;> cases typed
      exact ⟨_,kept,fit.put _ (liveAt_iff.mp slot ▸ before.slot _)⟩
  obtain ⟨_,eq,fit⟩ := restore ws _ [] ran
  rw [eq]
  exact SlotRelation.restore (before.clear xs _ _ (Shape.models o).vacant) xs fit

theorem Frames.valid.issue (prior : Frames.valid o m) (fresh : Origin.valid f m) :
    Frames.valid (issued o f ws) m := by
  unfold issued
  split
  · simpa using prior
  · intro unit member
    rcases List.mem_append.mp member with old | last
    · exact prior unit old
    · cases List.mem_singleton.mp last; exact fresh

private def coordinate (w : CallWindow) : Coordinate :=
  if w.count == .lit 0 then .empty else .unknown

private theorem cut_coordinate (cut : WindowSlice s w parent child) :
    (coordinate w).valid parent.start (extent n child) := by
  unfold coordinate
  split
  · rename_i zero
    exact fun _ _ hit => cut.empty (eq_of_beq zero) (n := max 1 n) (by simpa [extent] using hit)
  · exact True.intro

private def Shape.atWindow (frame : Nat) (d : Proc) (i : Nat) : Option CallWindow → Shape → Shape
  | some win, .bytes roots w n => .bytes (⟨frame,i,.start⟩::roots.advance (coordinate win)) (w && Hosted.editable d i) n
  | _, other => other

def rebase (frame : Nat) (row : Shapes) (d : Proc) (xs : List Nat) (ws : List CallWindow) : Shapes :=
  Array.ofFn fun j : Fin xs.length => row[xs[j]]!.atWindow frame d j.val (window ws j.val)

theorem rebase_width (j : Fin xs.length) :
    strides (rebase frame row d xs ws) j.val = strides row xs[j] := by
  unfold strides
  rw [getElem!_pos (rebase frame row d xs ws) j.val (by simp [rebase,j.isLt])]
  have same (k : Shape) win : (k.atWindow frame d j.val win).width = k.width := by
    cases win <;> cases k <;> rfl
  simp only [rebase,Array.getElem_ofFn,same]

private inductive Received (s : Slots) : Option CallWindow → Option Value → Option Value → Prop where
  | whole : Received s none v v
  | part (cut : WindowSlice s w parent child) : Received s (some w) (some (.byteView parent)) (some (.byteView child))

private theorem Received.shape {shape : Shape} (h : Received s win old new) (seen : Shape.holds o shape old)
    (cell : args[i]! = new) (picked : window ws i = win) (size : sizes i = shape.width)
    (units : ∀ w, win = some w → w.stride = shape.width) :
    (shape.atWindow o.length d i win).holds (issued o ⟨d,args,sizes⟩ ws) new := by
  cases h with
  | whole => exact seen.grow issued_grows
  | part cut =>
    obtain ⟨roots,w,n,rfl,prior⟩ := Shape.byte seen
    have within := enclosed (win := some _) cut units
    have narrow := (prior.grow (issued_grows (f := Origin.mk d args sizes) (ws := ws))).advance within (cut_coordinate cut)
    have someCut : ws.isEmpty = false := by cases ws <;> first | contradiction | rfl
    refine ⟨_,rfl,by simp,fun pos member => ?_⟩
    rcases List.mem_cons.mp member with rfl | earlier
    · refine ⟨⟨d,args,sizes⟩,_,by simp [issued,someCut],cell,?_,?_⟩
      · change sizes i = n at size
        dsimp only; rw [size]; exact .refl _
      · exact ⟨fun both => (Bool.and_eq_true_iff.mp both).2,rfl⟩
    · obtain ⟨_,_,frame,held,extent,allow,coordinate⟩ := narrow.2 pos earlier
      exact ⟨_,_,frame,held,extent,fun both => allow (Bool.and_eq_true_iff.mp both).1,coordinate⟩

private theorem prepared (ready : ∀ w ∈ ws, WindowInputs s xs w) (unique : (ws.map (·.position)).Nodup) :
    prepareCall s xs ws = .ok none ∨ ∃ args kept, prepareCall s xs ws = .ok (some (args,kept)) ∧
      ∀ j : Fin xs.length, Received s (window ws j.val) s[xs[j]]! args[j.val]! := by
  rcases prepare_exact ws ready unique with bad | ⟨args,kept,done,exactView⟩
  · exact .inl bad
  refine .inr ⟨args,kept,done,fun j => ?_⟩
  cases selected : window ws j.val with
  | none =>
    have plain : ∀ w ∈ ws, w.position ≠ j.val := by simpa [window] using selected
    rw [prepare_value done plain (List.getElem?_eq_getElem j.isLt)]
    exact .whole
  | some w =>
    have pos := List.find?_some selected
    have member := List.mem_of_find?_eq_some selected
    obtain ⟨_,_,original,actual,slice⟩ := exactView w member
    have eq : w.position = j.val := by simpa using pos
    rw [eq,getElem!_pos xs j.val j.isLt] at original
    rw [eq] at actual
    simp only [Fin.getElem_fin,original,actual]
    exact .part slice

private theorem Received.parent (seen : Received s w old (some (.byteView child))) :
    ∃ parent, old = some (.byteView parent) ∧ Portion s parent child w := by
  cases seen with
  | whole => exact ⟨_,rfl,rfl⟩
  | part narrow => exact ⟨_,rfl,narrow⟩

theorem projected (done : prepareCall s xs ws = .ok (some (actual,parents)))
    (bounds : ∀ w ∈ ws, w.position < xs.length) (unique : (ws.map (·.position)).Nodup)
    (j : Fin xs.length) (value : actual[j.val]! = some (.byteView v)) :
    ∃ parent, s[xs[j]]! = some (.byteView parent) ∧ Portion s parent v (window ws j.val) := by
  rcases prepared (preparedInputs done bounds) unique with bad | ⟨args,_,ran,views⟩
  · cases done.symm.trans bad
  cases done.symm.trans ran
  exact (value ▸ views j).parent

/-- Preflight cannot fault on typed operands. On success every byte
    in the new frame is backed, with exclusive writes even when one
    mutable input supplied multiple projected operands. -/
theorem Windowed.prepare (ok : Windowed d row f xs ws) (fit : Fit o row s)
    (base : Backed (strides row) s m ∧ ExclusiveOn (strides row) d s xs) :
    prepareCall s xs ws = .ok none ∨ ∃ args kept, prepareCall s xs ws = .ok (some (args,kept)) ∧
      let next := rebase o.length row f xs ws
      let fresh := Origin.mk f args (strides next)
      Fit (issued o fresh ws) next args ∧ Origin.valid fresh m := by
  have ready (w : CallWindow) (member : w ∈ ws) : WindowInputs s xs w := by
    obtain ⟨inside,view,i,n,_⟩ := ok.2.2.1 w member
    obtain ⟨_,_,v,_⟩ := fit.view view
    obtain ⟨_,x⟩ := fit.word i
    obtain ⟨_,y⟩ := fit.word n
    exact ⟨inside,_,_,_,v,x,y⟩
  rcases prepared ready ok.1 with bad|⟨args,kept,hit,ready⟩
  · exact .inl bad
  have size := prepare_size hit
  have bounded (i : Nat) (v : ByteView) (value : args[i]! = some (.byteView v)) : i < xs.length := by
    by_cases h : i < args.size
    · exact size ▸ h
    · rw [getElem!_neg args i h] at value; contradiction
  refine .inr ⟨args,kept,hit,?_,?_,?_⟩
  · refine ⟨by simp [rebase,size],fun j => ?_⟩
    by_cases valid : j < xs.length
    · rw [getElem!_pos (rebase o.length row f xs ws) j (by simp [rebase,valid])]
      simp only [rebase,Array.getElem_ofFn]
      have size := rebase_width (frame := o.length) (d := f) (row := row) (ws := ws) ⟨j,valid⟩
      exact (ready ⟨j,valid⟩).shape (fit.slot _) rfl rfl size (ok.advance ⟨j,valid⟩)
    · rw [getElem!_neg (rebase o.length row f xs ws) j (by simpa [rebase] using valid), getElem!_neg args j (by omega)]
      rfl
  · intro i v seen
    change args[i]! = _ at seen
    have atIndex := ready ⟨i,bounded _ _ seen⟩
    rw [seen] at atIndex
    obtain ⟨_,hv,view⟩ := atIndex.parent
    change valid m (extent (strides (rebase o.length row f xs ws) i) v)
    rw [rebase_width ⟨i,bounded _ _ seen⟩]
    exact (enclosed view (ok.advance ⟨i,bounded _ _ seen⟩)).backed (base.1 _ _ hv)
  · intro i j x y ne edit vx vy r b touchedX touchedY
    change args[i]! = _ at vx
    change args[j]! = _ at vy
    let a : Fin xs.length := ⟨i,bounded _ _ vx⟩
    let c : Fin xs.length := ⟨j,bounded _ _ vy⟩
    have left := ready a
    have right := ready c
    rw [show args[a.val]! = _ from vx] at left
    rw [show args[c.val]! = _ from vy] at right
    obtain ⟨l,hl,lx⟩ := left.parent
    obtain ⟨k,hk,ry⟩ := right.parent
    obtain ⟨w,positive,checked⟩ := ok.2.2.2 _ (requested a) edit
    change covers (extent (strides (rebase o.length row f xs ws) a.val) x) r b at touchedX
    rw [rebase_width a] at touchedX
    change covers (extent (strides (rebase o.length row f xs ws) c.val) y) r b at touchedY
    rw [rebase_width c] at touchedY
    have leftWidth := ok.advance a
    have rightWidth := ok.advance c
    by_cases same : xs[a] = xs[c]
    · rw [←same] at touchedY
      simp only [extent,Nat.max_eq_right (show 1 ≤ strides row xs[a] from positive)] at touchedX touchedY
      rw [same,hk] at hl
      cases hl
      rw [←same] at rightWidth
      exact lx.apart ry leftWidth rightWidth (checked _ (requested c) ne same) touchedX touchedY
    · exact base.2 _ (List.getElem_mem a.isLt) _ (List.getElem_mem c.isLt) l k same w hl hk _ _
        (touchedX.inside (enclosed lx leftWidth))
        (touchedY.inside (enclosed ry rightWidth))

def callShapes (frame : Nat) (row : Shapes) (d : Proc) (xs : List Nat) (ws : List CallWindow) :=
  if ws.isEmpty then gatherArgs row xs else rebase frame row d xs ws

theorem callSetup (fit : Fit o row s) (safe : Frames.valid o m)
    (ok : ws.isEmpty = false → Permitted d row xs ∧ Windowed d row f xs ws) :
    prepareCall s xs ws = .ok none ∨ ∃ args kept, prepareCall s xs ws = .ok (some (args,kept)) ∧
      let next := callShapes o.length row f xs ws
      let context := issued o ⟨f,args,strides next⟩ ws
      Fit context next args ∧ Frames.valid context m := by
  cases ws
  · simpa only [issued,callShapes,List.isEmpty_nil,↓reduceIte,List.append_nil] using
      Or.inr ⟨_,_,prepare_empty s xs,fit.gather xs,safe⟩
  obtain ⟨allowed,ready⟩ := ok rfl
  rcases ready.prepare fit (fit.valid safe allowed) with refused|⟨args,kept,take,shape,rights⟩
  · exact .inl refused
  · exact .inr ⟨_,_,take,shape,safe.issue rights⟩

end Vive.Core.Reference.Interleaving.Entry
