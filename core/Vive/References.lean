import Vive.System

/-!
A retained view is a weak locator, not the owner of its buffer. It can be
copied and kept after the buffer is freed. To dereference it, a task supplies
its own live System owner row. All four location components must still match.
Root instances issued by one factory have distinct realms; a child inherits
its parent's realm. The represented allocator uses natural epochs.
-/
namespace Vive.References

open Vive.Language
open Vive.System (Word Row)

inductive Right where | read | edit
  deriving DecidableEq, Repr

structure View where
  realm : Nat
  bank : Nat
  epoch : Nat
  offset : Word
  right : Right
  deriving DecidableEq, Repr

def capture (realm : Nat) (row : Row) (index : Word) (mode : Right) : Option View := do
  let .owner epoch cells := row.val | none
  if index.toNat < cells.size then return ⟨realm,row.bank,epoch,index,mode⟩ else none

def View.matches (v : View) (realm : Nat) (row : Row) : Bool :=
  match row.val with
  | .owner e cells => decide (v.realm = realm ∧ v.bank = row.bank ∧ v.epoch = e ∧ v.offset.toNat < cells.size)
  | _ => false

theorem matches_iff (v : View) (realm : Nat) (row : Row) :
    v.matches realm row = true ↔ v.realm = realm ∧ v.bank = row.bank ∧
      ∃ cells, row.val = .owner v.epoch cells ∧ v.offset.toNat < cells.size := by
  cases hv : row.val <;> simp [View.matches, hv]
  intro _ _
  constructor
  · rintro ⟨eq,hi⟩
    exact ⟨_, ⟨eq.symm, rfl⟩, hi⟩
  · rintro ⟨_,⟨eq,rfl⟩,hi⟩
    exact ⟨eq.symm,hi⟩

theorem retired_fails {v : View} (good : System.Accounted row) (receipt : v.epoch ∈ row.receipts) :
    v.matches realm row = false := by
  cases h : v.matches realm row
  · rfl
  · obtain ⟨_,_,cells,val,_⟩ := (matches_iff ..).mp h
    have nd := System.accounted_nodup good
    have fresh : v.epoch ∉ row.receipts := (List.nodup_cons.mp (by simpa [val, System.Val.liveEpochs] using nd : (v.epoch :: row.receipts).Nodup)).1
    exact False.elim (fresh receipt)

theorem foreign_fails {v : View} (foreign : v.realm ≠ realm ∨ v.bank ≠ row.bank) :
    v.matches realm row = false := by
  cases h : v.matches realm row
  · rfl
  · obtain ⟨r,b,_⟩ := (matches_iff ..).mp h
    exact False.elim (foreign.elim (· r) (· b))

abbrev Slots := List (Option View)
abbrev Ctx := System.Ctx × List (Option Right)
abbrev Cut := Nat × Nat

structure State where
  realm : Nat
  rows : System.State
  slots : Slots
  deriving Repr, DecidableEq

def slotTypes (s : Slots) := s.map (Option.map View.right)

/-- The factory is a trusted single issuer. Opening consecutive roots cannot
    reproduce a realm, even when their bank and epoch numbers start at zero. -/
structure Factory where
  nextRealm : Nat := 0
  deriving Repr

def Factory.open (f : Factory) (rows slots : Nat) : State × Factory :=
  (⟨f.nextRealm, System.initial rows, List.replicate slots none⟩, ⟨f.nextRealm + 1⟩)

theorem fresh_realm (f : Factory) (n k extra : Nat) :
    (f.open n k).1.realm ≠ ((⟨(f.open n k).2.nextRealm + extra⟩ : Factory).open n k).1.realm := by
  simp [Factory.open]; omega

inductive Op where
  | sys (op : System.Op)
  | capture (dst owner : Nat) (index : System.Arg) (mode : Right)
  | copy (src dst : Nat)
  | clear (dst : Nat)
  | load (dst owner refSlot : Nat)
  | store (owner refSlot : Nat) (value : System.Arg)
  deriving Repr

private def frame (types : List (Option Right)) (arms : Option System.Ctx × Option System.Ctx) :=
  (arms.1.map (·,types), arms.2.map (·,types))

private def checkedBase (op : System.Op) (t : Ctx) :=
  (System.checkOp op t.1).map (frame t.2)

def checkOp (t : Ctx) : Op → Option (Option Ctx × Option Ctx)
  | .sys op => checkedBase op t
  | .capture dst owner arg mode =>
    if t.2[dst]?.isSome && t.1[owner]? == some .owner && arg.typed t.1 then
      some (some (t.1,t.2.set dst (some mode)), some t)
    else none
  | .copy src dst =>
    match (t.2[src]?).join with
    | some mode => if t.2[dst]?.isSome then some (some (t.1,t.2.set dst (some mode)), none) else none
    | none => none
  | .clear dst => if t.2[dst]?.isSome then some (some (t.1,t.2.set dst none),none) else none
  | .load dst owner refSlot =>
    if (t.2[refSlot]?).join.isSome then checkedBase (.load dst owner (.lit 0)) t else none
  | .store owner refSlot value =>
    if (t.2[refSlot]?).join == some .edit then checkedBase (.store owner (.lit 0) value) t else none

private def liftBase (op : System.Op) (s : State) (env : Bool) : Option (Bool × State) :=
  (System.exec op s.rows env).map fun (arm,y) => (arm,{s with rows := y})

def guard (s : State) (owner refSlot : Nat) (edit : Bool) : Option View := do
  let v ← (s.slots[refSlot]?).join
  let row ← s.rows[owner]?
  if v.matches s.realm row && (!edit || v.right == .edit) then return v else none

private def born (s : State) (owner : Nat) (arg : System.Arg) (mode : Right) : Option View := do
  capture s.realm (← s.rows[owner]?) (← arg.eval s.rows) mode

def exec (s : State) (env : Bool) : Op → Option (Bool × State)
  | .sys op => liftBase op s env
  | .capture dst owner arg mode =>
    match born s owner arg mode with
    | none => some (false,s)
    | some v => some (true,{s with slots := s.slots.set dst (some v)})
  | .copy src dst =>
    match (s.slots[src]?).join with
    | some v => some (true,{s with slots := s.slots.set dst (some v)})
    | none => none
  | .clear dst => some (true,{s with slots := s.slots.set dst none})
  | .load dst owner refSlot =>
    match guard s owner refSlot false with
    | none => some (false,s)
    | some v => liftBase (.load dst owner (.lit v.offset)) s env
  | .store owner refSlot value =>
    match guard s owner refSlot true with
    | none => some (false,s)
    | some v => liftBase (.store owner (.lit v.offset) value) s env

def rules : Rules Ctx Op Cut where
  prim op t := checkOp t op
  split k t := do
    let (l,r) ← System.divide k.1 t.1
    let (a,b) ← System.divide k.2 t.2
    return ((l,a),(r,b))
  join _ l r := some (l.1 ++ r.1, l.2 ++ r.2)
  fits a b := a == b

def runtime : Runtime State Op Cut Bool Unit where
  prim op x _ e := (exec x e op).map fun (b,y) => .next b y ()
  split k x := do
    let (l,r) ← System.divide k.1 x.rows
    let (a,b) ← System.divide k.2 x.slots
    return (⟨x.realm,l,a⟩,⟨x.realm,r,b⟩)
  join _ l r := if l.realm = r.realm then some ⟨l.realm,l.rows ++ r.rows,l.slots ++ r.slots⟩ else none

abbrev Territory := Nat × List Nat

def Rep (d : Territory) (t : Ctx) (s : State) : Prop :=
  s.realm = d.1 ∧ System.Rep d.2 t.1 s.rows ∧ slotTypes s.slots = t.2

def model : Model Territory Ctx State Cut Unit where
  rep d t x _ := Rep d t x
  world _ := True
  family k d l r := l.1 = d.1 ∧ r.1 = d.1 ∧ System.Family k.1 d.2 l.2 r.2
  acts _ _ _ := True
  tolerates _ _ _ := True

private theorem bind_kind {s : Slots} {slot : Nat} {t : Right}
    (h : ((slotTypes s)[slot]?).join = some t) : ∃ v, (s[slot]?).join = some v ∧ v.right = t := by
  cases hs : s[slot]? with
  | none => simp [slotTypes, hs] at h
  | some opt =>
    cases opt with
    | none => simp [slotTypes, hs] at h
    | some v => exact ⟨v, by simp [hs], by simpa [slotTypes, hs] using h⟩

private theorem frame_pick (k : List (Option Right)) (arms : Option System.Ctx × Option System.Ctx)
    (b : Bool) : pick (frame k arms) b = (pick arms b).map (·, k) := by cases b <;> rfl

/-- A guarded operation calls the actual System primitive at the captured word
    offset. Failed identity/authority tests leave both memory and references intact. -/
theorem guarded_store (s : State) (owner slot : Nat) (value : System.Arg) (e : Bool) :
    exec s e (.store owner slot value) =
      match guard s owner slot true with
      | none => some (false,s)
      | some v => (System.exec (.store owner (.lit v.offset) value) s.rows e).map
          (fun (b,rows) => (b,{s with rows := rows})) := rfl

private theorem born_right {s : State} (h : born s i a mode = some v) : v.right = mode := by
  cases hr : s.rows[i]? <;> cases hi : a.eval s.rows <;> simp [born,hr,hi] at h
  rename_i r idx
  cases hv : r.val <;> simp [capture,hv] at h
  obtain ⟨_,rfl⟩ := h
  rfl

private abbrev PrimitiveSound (d : Territory) (s : State) (op : Op)
    (e : Bool) (arms : Option Ctx × Option Ctx) :=
  ∃ b y u, exec s e op = some (b,y) ∧ pick arms b = some u ∧ Rep d u y

private theorem base_sound (sys : Laws System.rules System.runtime System.model)
    (rep : Rep d t s) (ok : checkedBase op t = some arms) (env : Bool) :
    ∃ b y u, liftBase op s env = some (b,y) ∧ pick arms b = some u ∧ Rep d u y := by
  cases base : System.checkOp op t.1 with
  | none => simp [checkedBase,base] at ok
  | some outs =>
    have eq : frame t.2 outs = arms := by simpa [checkedBase,base] using ok
    subst arms
    rcases sys.primitive (d := d.2) (g := ()) (e := env) base rep.2.1 trivial with wait | ⟨b,z,_,u,raw,arm,typed,_,_⟩
    · cases hx : System.exec op s.rows env <;> simp [System.runtime,hx] at wait
    · cases hx : System.exec op s.rows env with
      | none => simp [System.runtime,hx] at raw
      | some pair =>
        obtain ⟨b',z'⟩ := pair
        simp [System.runtime,hx] at raw
        obtain ⟨rfl,rfl⟩ := raw
        exact ⟨b', {s with rows := z'}, (u,t.2), by simp [liftBase,hx], by simp [frame_pick,arm],
          rep.1, typed, rep.2.2⟩

private theorem load_false {t : Ctx} (ok : checkedBase (.load dst owner (.lit v)) t = some arms) :
    pick arms false = some t := by
  simp only [checkedBase, System.checkOp] at ok
  split at ok <;> simp [frame] at ok
  subst arms
  rfl

private theorem store_false {t : Ctx} (ok : checkedBase (.store owner (.lit v) arg) t = some arms) :
    pick arms false = some t := by
  simp only [checkedBase, System.checkOp] at ok
  split at ok <;> simp [frame] at ok
  subst arms
  rfl

private theorem primitive_sound (sys : Laws System.rules System.runtime System.model)
    (rep : Rep d t s) (ok : checkOp t op = some arms) (env : Bool) :
    PrimitiveSound d s op env arms := by
  cases op with
  | sys op => exact base_sound sys rep ok env
  | capture dst owner idx mode =>
    simp only [checkOp] at ok
    split at ok <;> try contradiction
    have ok := Option.some.inj ok
    subst arms
    cases hs : born s owner idx mode with
    | none => exact ⟨false,s,t,by simp [exec,hs],rfl,rep⟩
    | some v =>
      refine ⟨true,{s with slots := s.slots.set dst (some v)}, _, by simp [exec,hs],rfl,rep.1,rep.2.1,?_⟩
      simp [slotTypes, born_right hs, ← rep.2.2]
  | copy src dst =>
    cases srcTy : (t.2[src]?).join with
    | none => simp only [checkOp,srcTy,reduceCtorEq] at ok
    | some mode =>
      by_cases free : t.2[dst]?.isSome
      · simp only [checkOp,srcTy,if_pos free,Option.some.injEq] at ok
        subst arms
        obtain ⟨v,hs,modeEq⟩ := bind_kind (s := s.slots) (by simpa [rep.2.2] using srcTy)
        refine ⟨true,{s with slots := s.slots.set dst (some v)}, _, by simp only [exec,hs],rfl,rep.1,rep.2.1,?_⟩
        simp [slotTypes,modeEq,← rep.2.2]
      · simp only [checkOp,srcTy,if_neg free,reduceCtorEq] at ok
  | clear dst =>
    simp only [checkOp] at ok
    split at ok <;> try contradiction
    obtain rfl := Option.some.inj ok
    exact ⟨true,_,_,rfl,rfl,rep.1,rep.2.1,by simp [slotTypes,← rep.2.2]⟩
  | load dst owner ref =>
    simp only [checkOp] at ok
    split at ok <;> try contradiction
    cases g : guard s owner ref false with
    | none => exact ⟨false,s,t,by simp [exec,g],load_false ok,rep⟩
    | some v =>
      obtain ⟨b,y,u,raw,post,valid⟩ := base_sound sys rep
        (show checkedBase (.load dst owner (.lit v.offset)) t = some arms from ok) env
      exact ⟨b,y,u,by simpa [exec,g] using raw,post,valid⟩
  | store owner ref arg =>
    simp only [checkOp] at ok
    split at ok <;> try contradiction
    cases g : guard s owner ref true with
    | none => exact ⟨false,s,t,by simp [exec,g],store_false ok,rep⟩
    | some v =>
      obtain ⟨b,y,u,raw,post,valid⟩ := base_sound sys rep
        (show checkedBase (.store owner (.lit v.offset) arg) t = some arms from ok) env
      exact ⟨b,y,u,by simpa [exec,g] using raw,post,valid⟩

private theorem divide_typed {s : Slots} (found : System.divide n (slotTypes s) = some (a,b)) :
    ∃ l r, System.divide n s = some (l,r) ∧ slotTypes l = a ∧ slotTypes r = b := by
  unfold System.divide at found
  split at found
  next bound =>
    cases found
    have enough : n ≤ s.length := by simpa [slotTypes] using bound
    refine ⟨s.take n,s.drop n,by simp [System.divide,enough],?_,?_⟩ <;> simp [slotTypes]
  next => contradiction

theorem laws_of_system (sys : Laws System.rules System.runtime System.model) : Laws rules runtime model where
  widen := by
    intro d s t x g h ok
    have eq : s = t := by simpa [rules] using h
    exact eq ▸ ok
  refl := by simp [model]
  stable := fun _ h => h
  descend := fun _ _ => ⟨trivial,trivial⟩
  left := fun _ _ => ⟨trivial,trivial⟩
  right := fun _ _ => ⟨trivial,trivial⟩
  primitive := by
    intro op t outs d x g e rule rep _
    obtain ⟨b,y,u,raw,branch,valid⟩ := primitive_sound sys rep rule e
    exact .inr ⟨b,y,(),u,by simp [runtime,raw],branch,valid,trivial,trivial⟩
  partition := by
    intro k d t l r s g checked rep _
    cases so : System.divide k.1 t.1 <;> cases sv : System.divide k.2 t.2 <;> simp [rules,so,sv] at checked
    rename_i parts refs
    obtain ⟨lRows,rRows,ld,rd,actual,family,lt,rt⟩ := sys.partition (d := d.2) (g := ()) so rep.2.1 trivial
    obtain ⟨lRef,rRef,refCut,lTyped,rTyped⟩ := divide_typed (s := s.slots) (by simpa [rep.2.2] using sv)
    obtain ⟨rfl,rfl⟩ := checked
    have rowsCut : System.divide k.1 s.rows = some (lRows,rRows) := actual
    refine ⟨⟨s.realm,lRows,lRef⟩,⟨s.realm,rRows,rRef⟩,(s.realm,ld),(s.realm,rd),
      by simp [runtime,refCut,rowsCut],
      ⟨rep.1,rep.1,family⟩,⟨rfl,lt,lTyped⟩,⟨rfl,rt,rTyped⟩⟩
  recombine := by
    intro k d l r t u v x y g joined family left right _
    obtain rfl := Option.some.inj joined
    obtain ⟨z,hz,hrep⟩ := sys.recombine (g := ()) (t := t.1 ++ u.1)
      (show System.rules.join k.1 t.1 u.1 = some _ from rfl) family.2.2 left.2.1 right.2.1 trivial
    have realms : x.realm = y.realm := left.1.trans (family.1.trans (family.2.1.symm.trans right.1.symm))
    have rows : x.rows ++ y.rows = z := Option.some.inj hz
    refine ⟨⟨x.realm,z,x.slots ++ y.slots⟩,by simp [runtime,realms,rows],left.1.trans family.1,hrep,?_⟩
    simp [slotTypes,← left.2.2,← right.2.2]

theorem laws : Laws rules runtime model := laws_of_system System.laws

/-- A newly issued root has a concrete memory and descriptor interpretation
    without any caller-provided ownership witnesses. -/
theorem issued_root (f : Factory) (n k : Nat) : Rep (f.nextRealm,List.range n)
    (List.replicate n .vacant,List.replicate k none) (f.open n k).1 := by
  exact ⟨rfl, System.initial_rep n, by simp [Factory.open,slotTypes]⟩

theorem checked_root (program : Program Ctx Op Cut) (ok : check rules program = true)
    (found : program[proc]? = some decl) (start : decl.entry = (List.replicate n .vacant,List.replicate k none))
    (f : Factory) (turns : List (Turn Bool)) :
    ∃ out, run runtime (erase program) (.active proc 0 (f.open n k).1) () turns = some (out,()) ∧
      Typed rules model program (f.nextRealm,List.range n) () decl.exits out ∧
      ∀ b s, out.result? = some (b,s) → Rep (f.nextRealm,List.range n) (pick decl.exits b) s := by
  obtain ⟨out,g,ran,typed,_,returns⟩ := Language.checked_run laws ok found
    (start ▸ issued_root f n k) trivial turns
  cases g
  exact ⟨out,ran,typed,returns⟩

private theorem resolved (g : guard s owner slot write = some v) :
    (s.slots[slot]?).join = some v ∧ ∃ row, s.rows[owner]? = some row ∧
      v.matches s.realm row = true ∧ (write = true → v.right = .edit) := by
  cases hv : (s.slots[slot]?).join with
  | none => simp only [guard,hv] at g; contradiction
  | some key =>
    cases hr : s.rows[owner]? with
    | none => simp only [guard,hv,hr] at g; contradiction
    | some r =>
      simp only [guard,hv,hr] at g
      simp at g
      obtain ⟨⟨active,allowed⟩,rfl⟩ := g
      exact ⟨rfl,r,rfl,active,fun h => by simpa [h] using allowed⟩

/-- The caller's presented row, the descriptor origin and the loaded cell are
    tied together by a successful lookup. -/
theorem resolved_read (g : guard s o i false = some v) (dst : Nat) (env : Bool) :
    ∃ r cells, s.rows[o]? = some r ∧ v.realm = s.realm ∧ v.bank = r.bank ∧
      r.val = .owner v.epoch cells ∧ v.offset.toNat < cells.size ∧ exec s env (.load dst o i) = some
        (true,{s with rows := System.putWord s.rows dst (cells[v.offset.toNat]?.getD 0)}) := by
  obtain ⟨_,r,row,yes,_⟩ := resolved g
  obtain ⟨realm,bank,cells,val,hi⟩ := (matches_iff ..).mp yes
  refine ⟨r,cells,row,realm,bank,val,hi,?_⟩
  simp [exec,g,liftBase,System.exec,Vive.Core.IR.Arg.eval,row,val,System.Val.kind,Row.read?,hi]

theorem resolved_write (g : guard s o i true = some v) (word : Word) (env : Bool) :
    ∃ r cells, s.rows[o]? = some r ∧ v.realm = s.realm ∧ v.bank = r.bank ∧
      v.right = .edit ∧ r.val = .owner v.epoch cells ∧ v.offset.toNat < cells.size ∧
      exec s env (.store o i (.lit word)) = some
        (true,{s with rows := s.rows.set o {r with val := .owner v.epoch (cells.setIfInBounds v.offset.toNat word)}}) := by
  obtain ⟨_,r,row,yes,perm⟩ := resolved g
  obtain ⟨realm,bank,cells,val,hi⟩ := (matches_iff ..).mp yes
  refine ⟨r,cells,row,realm,bank,perm rfl,val,hi,?_⟩
  simp [exec,g,liftBase,System.exec,Vive.Core.IR.Arg.eval,row,val,System.Val.kind,Row.write?,hi]

/-- A sibling can receive a copy of a descriptor while the other sibling owns
    its bank. No owner slot in this child can authorize that descriptor. -/
theorem sibling_denied (family : model.family k d l r) (right : Rep r t s)
    (belongs : v.bank ∈ l.2) (copied : (s.slots[i]?).join = some v) :
    guard s o i write = none := by
  cases hit : guard s o i write with
  | none => rfl
  | some key =>
    obtain ⟨which,row,found,matchOK,_⟩ := resolved hit
    obtain rfl := Option.some.inj (copied.symm.trans which)
    have bank := ((matches_iff ..).mp matchOK).2.1
    have inRight := right.2.1.bankPerm.mem_iff.mp (List.mem_map_of_mem (f := Row.bank) (List.mem_of_getElem? found))
    exact False.elim ((System.sibling_banks_disjoint family.2.2 _ belongs) (bank ▸ inRight))

/-- A closed and immediately reallocated physical bank must reject the old
    descriptor even at an in-bounds offset in the new occupant. -/
theorem close_reuse {v : View} (good : System.Accounted row)
    (live : v.matches realm row = true) (close : row.close? = some closed)
    (openAgain : closed.alloc? n = some newRow) : v.matches realm newRow = false := by
  obtain ⟨_,_,old,val,_⟩ := (matches_iff ..).mp live
  have hFresh := System.epoch_fresh good
  have different : v.epoch ≠ row.next := fun same => hFresh (by simp [val,← same,System.Val.liveEpochs])
  simp [Row.close?,val] at close
  subst closed
  obtain rfl := Option.some.inj openAgain
  simp [View.matches,Row.kill,different]

namespace Examples

private abbrev Proc := Language.Proc Ctx Op Cut
private abbrev Program := Language.Program Ctx Op Cut
private def bare : Ctx := ([.owner,.word],[none])
private def live : Ctx := ([.owner,.word],[some .edit])
private def freed : Ctx := ([.vacant,.word],[some .edit])
private def emptyWithView : Ctx := ([.vacant,.vacant],[some .edit])
private def empty : Ctx := ([.vacant,.vacant],[none])

private def mainState : State :=
  ⟨0,[⟨0,1,.owner 0 #[43],[],[]⟩,⟨1,0,.word 88,[],[]⟩],[none]⟩

/-- Slot zero is freed and reused, with the exact same in-bounds offset. Success
    would wrongly report reading the replacement object. The absent edge retains
    the scalar sentinel, then releases the replacement. -/
def rebound : Program := [⟨bare,(live,empty), [
  (bare,.prim (.capture 0 0 (.lit 0) .edit) 1 5),
  (live,.prim (.sys (.release 0)) 2 5),
  (freed,.prim (.sys (.allocate 0 (.lit 1))) 3 6),
  (live,.prim (.load 1 0 0) 7 4),
  (live,.prim (.sys .cleanup) 8 8),
  (bare,.prim (.sys .cleanup) 9 9),
  (freed,.prim (.sys .cleanup) 8 8),
  (live,.ret true),
  (emptyWithView,.prim (.clear 0) 9 9),
  (empty,.ret false)]⟩]

private def withSetup (p : Program) : Program :=
  let sig := (p[0]?.map Language.Proc.exits).getD (empty,empty)
  p ++ [⟨empty,sig,[
    (empty,.prim (.sys (.allocate 0 (.lit 1))) 1 0),
    (([.owner,.vacant],[none]),.prim (.sys (.set 1 (.lit 88))) 2 2),
    (bare,.prim (.sys (.store 0 (.lit 0) (.lit 43))) 3 3),
    (bare,.tail 0)]⟩]

private def inspect (p : Program) (n : Nat) (rightFirst : Bool) :=
  let turns : List (Turn Bool) := (List.range (4+n)).map fun i =>
    {path := [if i % 2 = 0 then !rightFirst else rightFirst],env := true}
  let start := ((⟨0⟩ : Factory).open 2 1).1
  (run runtime (erase (withSetup p)) (.active p.length 0 start) () turns).map Prod.fst

example : check rules (withSetup rebound) = true := by decide
example : (inspect rebound 4 false).bind (fun m => match m with
    | .active _ label s => (System.getWord? s.rows 1).map (label, ·) | _ => none) =
    some (4,88) := by decide
example : (inspect rebound 12 false).bind (fun m => m.result?.map
    (fun (ok,s) => (ok,s.rows.flatMap Row.terminalIds))) = some (false,[(0,1),(0,0)]) := by decide

private def writer : Ctx := ([.owner],[some .edit])
private def other : Ctx := ([.word],[])
private def parallel : Proc := ⟨live,(live,live),[
  (live,.fork (1,1) 2 3 1 2),(live,.ret true),(live,.ret false)]⟩
private def store : Proc := ⟨writer,(writer,writer),[
  (writer,.prim (.store 0 0 (.lit 55)) 1 2),(writer,.ret true),(writer,.ret false)]⟩
private def idle : Proc := ⟨other,(other,other),[(other,.ret true)]⟩

/-- Pass the descriptor and owner through a call, partition them to the same
    fork arm, change the actual word, rejoin, and read it back in the caller. -/
def retainedCall : Program := [
  ⟨bare,(live,bare),[
    (bare,.prim (.capture 0 0 (.lit 0) .edit) 1 5),
    (live,.call (2,1) 1 2 3),
    (live,.prim (.load 1 0 0) 4 3),
    (live,.prim (.clear 0) 5 5),
    (live,.ret true),(bare,.ret false)]⟩,parallel,store,idle]

private def valueAtReturn (p : Program) (rightFirst : Bool) :=
  (inspect p 40 rightFirst).bind fun m => do
    let (ok,s) ← m.result?
    return (ok,← System.getWord? s.rows 1)

example : check rules (withSetup retainedCall) = true ∧ valueAtReturn retainedCall false = some (true,55) ∧
    valueAtReturn retainedCall true = some (true,55) := by decide

-- Copying a view preserves its mode, including when the destination register
-- previously held an edit-capable view.
example : checkOp ([.owner],[some .read,some .edit]) (.copy 0 1) =
    some (some ([.owner],[some .read,some .read]),none) := rfl
example : checkOp ([.owner],[some .read]) (.store 0 0 (.lit 4)) = none := rfl

-- The same bank and epoch in a different instance cannot resolve. Both
-- instances come from one issuer and have identical local allocation histories.
private def otherRealm := (Factory.mk 0 |>.open 2 1).2.open 2 1 |>.1.realm
private def key : View := ⟨0,0,0,0,.edit⟩
example : guard {mainState with realm := otherRealm, slots := [some key]} 0 0 false = none := by decide

-- The bank identity travels with its owner through three real System moves.
-- Both allocations have epoch zero. The replacement in slot zero is unrelated.
private def swapped : Option State := do
  let s : State := ⟨0,[⟨0,1,.owner 0 #[43],[],[]⟩,⟨1,1,.owner 0 #[99],[],[]⟩,Row.empty 2],[some key]⟩
  let (_,s) ← exec s true (.sys (.move 0 2))
  let (_,s) ← exec s true (.sys (.move 1 0))
  let (_,s) ← exec s true (.sys (.move 2 1))
  return s
example : swapped.map (fun s => (guard s 0 0 false,guard s 1 0 false)) = some (none,some key) := by decide

end Examples
end Vive.References
