-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Prelude
import Vive.Core.ByteWindows

/-! From caller permissions and checked window operands to worker backing. -/
namespace Vive.Core.Reference.Interleaving.Entry

def window (ws : List CallWindow) (j : Nat) := ws.find? (fun w => w.position == j)
private def editable (d : Proc) (i : Nat) := d.slots[i]!.ty == .mutbytes

/-- Repeated actuals use the same window separation test as Core. -/
def Windowed (caller : Proc) (row : Shapes) (callee : Proc) (xs : List Nat) (ws : List CallWindow) : Prop :=
  (ws.map (·.position)).Nodup ∧ xs.length = callee.args.length ∧
  (∀ w ∈ ws, w.position < xs.length ∧ row[xs[w.position]!]!.origin?.isSome = true ∧
    word row w.start = true ∧ word row w.count = true) ∧
  ∀ i : Fin xs.length, editable callee i.val = true → editable caller xs[i] = true ∧
    ∀ j : Fin xs.length, i.val ≠ j.val → xs[i] = xs[j] → windowsApart (window ws i.val) (window ws j.val) = true

instance (d row f xs ws) : Decidable (Windowed d row f xs ws) := by unfold Windowed; infer_instance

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

private def Shape.atWindow (frame : Nat) (d : Proc) (i : Nat) : Option CallWindow → Shape → Shape
  | some _, .bytes roots w => .bytes ((frame,i)::roots) (w && editable d i)
  | _, other => other

def rebase (frame : Nat) (row : Shapes) (d : Proc) (xs : List Nat) (ws : List CallWindow) : Shapes :=
  Array.ofFn fun j : Fin xs.length => row[xs[j]]!.atWindow frame d j.val (window ws j.val)

private inductive Received (s : Slots) : Option CallWindow → Option Value → Option Value → Prop where
  | whole : Received s none v v
  | part (cut : WindowSlice s w parent child) : Received s (some w) (some (.byteView parent)) (some (.byteView child))

private theorem Received.shape {shape : Shape} (h : Received s win old new) (seen : Shape.holds o shape old)
    (cell : args[i]! = new) (picked : window ws i = win) :
    (shape.atWindow o.length d i win).holds (issued o ⟨d,args⟩ ws) new := by
  cases h with
  | whole => exact seen.grow issued_grows
  | part cut =>
    obtain ⟨roots,w,rfl,prior⟩ := Shape.byte seen
    obtain ⟨_,_,_,_,hit⟩ := cut
    have narrow := (prior.grow (issued_grows (f := Origin.mk d args) (ws := ws))).narrow (ByteView.window_within hit)
    have someCut : ws.isEmpty = false := by cases ws <;> first | contradiction | rfl
    refine ⟨_,rfl,by simp,fun pos member => ?_⟩
    rcases List.mem_cons.mp member with rfl | earlier
    · exact ⟨⟨d,args⟩,_,by simp [issued,someCut],cell,.refl _,fun both => (Bool.and_eq_true_iff.mp both).2⟩
    · obtain ⟨_,_,frame,held,extent,allow⟩ := narrow.2 pos earlier
      exact ⟨_,_,frame,held,extent,fun both => allow (Bool.and_eq_true_iff.mp both).1⟩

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

def Portion (s : Slots) (parent child : ByteView) : Option CallWindow → Prop
  | none => child = parent
  | some win => WindowSlice s win parent child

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

theorem Portion.within (r : Portion s parent child w) :
    ByteOrigin.Within parent child := by
  cases w with
  | none => cases r; exact .refl _
  | some win =>
    obtain ⟨_,_,_,_,view⟩ := r
    exact ByteView.window_within view

theorem Portion.backed (r : Portion s parent child w) (ok : Interleaving.valid m parent) :
    Interleaving.valid m child :=
  r.within.backed ok

theorem Portion.inside (r : Portion s parent child w) (hit : covers child region offset) :
    covers parent region offset :=
  covers.inside r.within hit

private theorem touched (r : WindowSlice s win parent child) (hit : covers child region offset) :
    ∃ start count, readArg s win.start = .ok start ∧ readArg s win.count = .ok count ∧
      parent.start + start.toNat ≤ offset ∧ offset < parent.start + start.toNat + count.toNat := by
  obtain ⟨i,n,lo,hi,view⟩ := r
  refine ⟨i,n,lo,hi,?_⟩
  unfold ByteView.window at view
  split at view <;> cases view
  dsimp [covers] at hit
  split at hit <;> simp_all <;> omega

private theorem empty (r : WindowSlice s win parent child) (zero : win.count = .lit 0)
    (hit : covers child region offset) : False := by
  obtain ⟨_,_,_,n,lower,upper⟩ := touched r hit
  rw [zero] at n
  cases n
  simp at upper
  omega

theorem Portion.apart (left : Portion s parent x a) (right : Portion s parent y b)
    (ok : windowsApart a b = true) (l : covers x r i) (h : covers y r i) : False := by
  cases a <;> cases b
  · contradiction
  · exact empty right (by simpa [windowsApart] using ok) h
  · exact empty left (by simpa [windowsApart] using ok) l
  · simp only [windowsApart,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,u,un,ux,uy⟩ := touched left l
    obtain ⟨_,_,v,vn,vx,vy⟩ := touched right h
    rcases ok with ((zero | zero) | before) | before
    · exact empty left zero l
    · exact empty right zero h
    · have := ByteRanges.Window.before_sound before u un v
      omega
    · have := ByteRanges.Window.before_sound before v vn u
      omega

/-- Preflight cannot fault on typed operands. On success every byte
    in the new frame is backed, with exclusive writes even when one
    mutable input supplied multiple projected operands. -/
theorem Windowed.prepare (ok : Windowed d row f xs ws) (fit : Fit o row s)
    (base : Backed s m ∧ ExclusiveOn d s xs) :
    prepareCall s xs ws = .ok none ∨ ∃ args kept, prepareCall s xs ws = .ok (some (args,kept)) ∧
      Fit (issued o ⟨f,args⟩ ws) (rebase o.length row f xs ws) args ∧ Origin.valid ⟨f,args⟩ m := by
  have ready (w : CallWindow) (member : w ∈ ws) : WindowInputs s xs w := by
    obtain ⟨inside,view,i,n⟩ := ok.2.2.1 w member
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
      exact (ready ⟨j,valid⟩).shape (fit.slot _) rfl rfl
    · rw [getElem!_neg (rebase o.length row f xs ws) j (by simpa [rebase] using valid), getElem!_neg args j (by omega)]
      rfl
  · intro i v seen
    change args[i]! = _ at seen
    have atIndex := ready ⟨i,bounded _ _ seen⟩
    rw [seen] at atIndex
    obtain ⟨_,hv,view⟩ := atIndex.parent
    exact view.backed (base.1 _ _ hv)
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
    obtain ⟨w,checked⟩ := ok.2.2.2 a edit
    by_cases same : xs[a] = xs[c]
    · rw [same,hk] at hl
      cases hl
      exact lx.apart ry (checked c ne same) touchedX touchedY
    · exact base.2 _ (List.getElem_mem a.isLt) _ (List.getElem_mem c.isLt) l k same w hl hk _ _ (lx.inside touchedX) (ry.inside touchedY)

def callShapes (frame : Nat) (row : Shapes) (d : Proc) (xs : List Nat) (ws : List CallWindow) :=
  if ws.isEmpty then gatherArgs row xs else rebase frame row d xs ws

theorem callSetup (fit : Fit o row s) (safe : Frames.valid o m)
    (ok : ws.isEmpty = false → Permitted d row xs ∧ Windowed d row f xs ws) :
    prepareCall s xs ws = .ok none ∨ ∃ args kept, prepareCall s xs ws = .ok (some (args,kept)) ∧
      Fit (issued o ⟨f,args⟩ ws) (callShapes o.length row f xs ws) args ∧ Frames.valid (issued o ⟨f,args⟩ ws) m := by
  cases ws
  · simpa only [issued,callShapes,List.isEmpty_nil,↓reduceIte,List.append_nil] using
      Or.inr ⟨_,_,prepare_empty s xs,fit.gather xs,safe⟩
  obtain ⟨allowed,ready⟩ := ok rfl
  rcases ready.prepare fit (fit.valid safe allowed) with refused|⟨args,kept,take,shape,rights⟩
  · exact .inl refused
  · exact .inr ⟨_,_,take,shape,safe.issue rights⟩

end Vive.Core.Reference.Interleaving.Entry
