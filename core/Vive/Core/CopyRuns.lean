import Vive.Core.CopyMemory

/-! Recognize checked contiguous copy loops by following their actual successors.
    Private words may change freely. The only observed mutation is the destination. -/
namespace Vive.Core.CopyRuns

private inductive Link (p : CheckedProc) : Nat → Nat → Prop where
  | same : Link p pc pc
  | jump (atPC : p.code[pc]? = some (.jump dst)) : Link p pc dst

private theorem Link.edge (h : Link p a b) : a = b ∨ p.code[a]? = some (.jump b) := by
  cases h with | same => exact Or.inl rfl | jump atPC => exact Or.inr atPC

private def target (p : CheckedProc) (pc : Nat) : {dst // Link p pc dst} :=
  match atPC : p.code[pc]? with
  | some (.jump dst) => ⟨dst,.jump atPC⟩
  | _ => ⟨pc,.same⟩

private inductive Spelling where
  | len (limit view : Nat)
  | set (dst : Nat) (v : UInt64)
  | sub (dst limit index : Nat)
  | add (dst index : Nat) (v : UInt64)
  | enough (w : UInt64) (room : Nat)
  | below (room : Nat) (w : UInt64)
  | eq (x y : Nat)
  | lt (x y : Nat)
  | read (dst view index : Nat) (layout : ByteLayout)
  | write (view index word : Nat) (layout : ByteLayout)
  deriving Inhabited

private def Spelling.op : Spelling → Op
  | .len d v => .len d v
  | .set d w => .set d (.lit w)
  | .sub d n i => .bin .sub d (.reg n) (.reg i)
  | .add d i w => .bin .add d (.reg i) (.lit w)
  | .enough w r => .cmp .le (.lit w) (.reg r)
  | .below r w => .cmp .lt (.reg r) (.lit w)
  | .eq x y => .cmp .eq (.reg x) (.reg y)
  | .lt x y => .cmp .lt (.reg x) (.reg y)
  | .read d v i lay => .byteLoad d v (.reg i) lay
  | .write v i d lay => .byteStore v (.reg i) (.reg d) lay

private def spell : (op : Op) → Option {s : Spelling // s.op = op}
  | .len d v => some ⟨.len d v,rfl⟩
  | .set d (.lit w) => some ⟨.set d w,rfl⟩
  | .bin .sub d (.reg n) (.reg i) => some ⟨.sub d n i,rfl⟩
  | .bin .add d (.reg i) (.lit w) => some ⟨.add d i w,rfl⟩
  | .cmp .le (.lit w) (.reg r) => some ⟨.enough w r,rfl⟩
  | .cmp .lt (.reg r) (.lit w) => some ⟨.below r w,rfl⟩
  | .cmp .eq (.reg x) (.reg y) => some ⟨.eq x y,rfl⟩
  | .cmp .lt (.reg x) (.reg y) => some ⟨.lt x y,rfl⟩
  | .byteLoad d v (.reg i) lay => some ⟨.read d v i lay,rfl⟩
  | .byteStore v (.reg i) (.reg d) lay => some ⟨.write v i d lay,rfl⟩
  | _ => none

private structure Step (p : CheckedProc) (start : Nat) where
  pc : Nat
  yes : Nat
  no : Nat
  form : Spelling
  reached : Link p start pc
  checked : p.code[pc]? = some (.step form.op yes no)

private def step? (p : CheckedProc) (start : Nat) : Option (Step p start) := do
  let dst := target p start
  match h : p.code[dst.val]? with
  | some (.step op yes no) =>
    let s ← spell op
    return ⟨dst.val,yes,no,s.val,dst.property,s.property.symm ▸ h⟩
  | _ => none

private def returns (p : CheckedProc) (pc : Nat) (ok : Bool) :=
  match p.code[(target p pc).val]? with
  | some (.ret result) => result == ok
  | _ => false

private def samePC (p : CheckedProc) (a b : Nat) := (target p a).val == (target p b).val

private theorem layout_eq {a b : ByteLayout} (same : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases same

private def readAt? (form : Spelling) (src i : Nat) :
    Option {k : Nat × ByteLayout // form = .read k.1 src i k.2} :=
  match form with
  | .read v s j lay => if h : s = src ∧ j = i then some ⟨(v,lay),by simp [h.1,h.2]⟩ else none
  | _ => none

private def storeAt? (form : Spelling) (index v : Nat) (layout : ByteLayout) :
    Option {dst // form = .write dst index v layout} :=
  match form with
  | .write dst j w l =>
    if h : j = index ∧ w = v ∧ (l == layout) = true then
      some ⟨dst,by simp [h.1,h.2.1,layout_eq h.2.2]⟩ else none
  | _ => none

private def advanceAt? (form : Spelling) (i width : Nat) :
    Option {k : UInt64 // form = .add i i k ∧ k.toNat = width} :=
  match form with
  | .add d j k =>
    if h : d = i ∧ j = i ∧ k.toNat = width then some ⟨k,by simp [h.1,h.2.1,h.2.2]⟩ else none
  | _ => none

/-- The instruction and successor facts for the actual checked field body. -/
private structure Field (p : CheckedProc) where
  body : Nat
  back : Nat
  source : Nat
  index : Nat
  dest : Nat
  value : Nat
  layout : ByteLayout
  delta : UInt64
  read : Step p body
  store : Step p read.yes
  bump : Step p store.yes
  loadAt : read.form = .read value source index layout
  storeAt : store.form = .write dest index value layout
  bumpAt : bump.form = .add index index delta
  stride : delta.toNat = layout.bytes
  loopBack : samePC p bump.yes back = true
  separate : value ≠ index ∧ value ≠ dest
  refuses : returns p read.no false = true ∧ returns p store.no false = true

private def field? (p : CheckedProc) (body back src i : Nat) : Option (Field p) := do
  let read ← step? p body
  let kind ← readAt? read.form src i
  let store ← step? p read.yes
  let dst ← storeAt? store.form i kind.val.1 kind.val.2
  let bump ← step? p store.yes
  let amount ← advanceAt? bump.form i kind.val.2.bytes
  if h : samePC p bump.yes back = true ∧ (kind.val.1 ≠ i ∧ kind.val.1 ≠ dst.val) ∧
      (returns p read.no false = true ∧ returns p store.no false = true) then
    return ⟨body,back,src,i,dst.val,kind.val.1,kind.val.2,amount.val,read,store,bump,
      kind.property,dst.property,amount.property.1,amount.property.2,h.1,h.2.1,h.2.2⟩
  else none

private def tail? (p : CheckedProc) (head src index limit : Nat) : Option (Field p) := do
  let test ← step? p head
  let (body,finish) ← match test.form with
    | .eq i n => if i == index && n == limit then some (test.no,test.yes) else none
    | .lt i n => if i == index && n == limit then some (test.yes,test.no) else none
    | _ => none
  guard (returns p finish true)
  let field ← field? p body head src index
  guard (field.layout == .u8)
  return field

/-- All named slots come from the program. A whole-procedure match admits no
    externally visible scalar or owner and requires distinct source and destination. -/
structure Copy where
  source : Nat
  dest : Nat
  width : Nat
  deriving DecidableEq

private structure Witness (p : CheckedProc) where
  tail : Field p
  wide : Option (Field p)

private def Witness.copy (w : Witness p) : Copy :=
  ⟨w.tail.source,w.tail.dest,(w.wide.map (·.layout.bytes)).getD 1⟩

private def discover (p : CheckedProc) : Option (Witness p) := do
  guard (p.decl.args.length == 2 && p.decl.locals.length ≥ 3)
  let len ← step? p 0
  let .len n src := len.form | none
  let arg ← p.decl.args[src]?
  guard (arg.live && (arg.ty == .bytes || arg.ty == .mutbytes))
  let zero ← step? p len.yes
  let .set i 0 := zero.form | none
  let first ← step? p zero.yes
  let (tail, words) ← match first.form with
    | .sub room limit index => do
      guard (limit == n && index == i)
      let cmp ← step? p first.yes
      let (k,body,tail) ← match cmp.form with
        | .enough w r => if r == room then some (w,cmp.yes,cmp.no) else none
        | .below r w => if r == room then some (w,cmp.no,cmp.yes) else none
        | _ => none
      let wide ← field? p body zero.yes src i
      guard (1 < wide.layout.bytes && k.toNat == wide.layout.bytes)
      pure (tail,some (room,wide))
    | _ => pure (zero.yes,none)
  let last ← tail? p tail src i n
  let dst := last.dest
  let arg ← p.decl.args[dst]?
  guard (src != dst && arg.live && arg.ty == .mutbytes)
  let mut locals := [n,i,last.value]
  if let some (room,wide) := words then
    guard (wide.dest == dst && room != wide.value && room != last.value &&
      wide.value != i && wide.value != n)
    locals := room :: locals
  guard (locals.Nodup && (locals ++ words.toList.map (fun item => item.2.value)).all
    fun j => 2 ≤ j && (p.decl.slots[j]?).any (·.ty == .word))
  return ⟨last,words.map (·.2)⟩

structure Plan (p : CheckedProc) where
  private witness : Witness p
  private matched : discover p = some witness

def Plan.copy (plan : Plan p) := plan.witness.copy

def analyze (p : CheckedProc) : Option (Plan p) :=
  match result : discover p with
  | some c => some ⟨c,result⟩
  | none => none

/-- A tiny forwarding body calls a single certified copy and may read a view's
    length for its word result. It cannot participate in a recursive cycle. -/
def forwards (p : CheckedProc) (copy : String → Bool) : Bool := Id.run do
  if p.code.size > 7 then return false
  let mut called := false
  for ins in p.code do
    match ins with
    | .step (.call name [] _ []) .. =>
      if called || !copy name then return false
      called := true
    | .step (.len ..) .. | .jump _ | .ret _ => pure ()
    | _ => return false
  return called

/-- The actual field instructions whose values and effects the replacement uses. -/
structure Pair (p : CheckedProc) where
  source : Nat
  dest : Nat
  index : Nat
  value : Nat
  layout : ByteLayout
  loadPC : Nat
  storePC : Nat
  loaded : Nat
  readNo : Nat
  stored : Nat
  storeNo : Nat
  loadHit : p.code[loadPC]? = some (.step (.byteLoad value source (.reg index) layout) loaded readNo)
  storeHit : p.code[storePC]? = some (.step (.byteStore dest (.reg index) (.reg value) layout) stored storeNo)
  linked : loaded = storePC ∨ p.code[loaded]? = some (.jump storePC)
  separate : value ≠ index ∧ value ≠ dest

private def Field.pair (f : Field p) : Pair p :=
  ⟨f.source,f.dest,f.index,f.value,f.layout,f.read.pc,f.store.pc,f.read.yes,f.read.no,f.store.yes,f.store.no,
   by simpa [f.loadAt,Spelling.op] using f.read.checked,
   by simpa [f.storeAt,Spelling.op] using f.store.checked,
   f.store.reached.edge,
   f.separate⟩

/-- A recognized byte-only copy has its tail field; a grouped copy has both. -/
def Plan.pairs (plan : Plan p) : List (Pair p) :=
  plan.witness.wide.toList.map Field.pair ++ [plan.witness.tail.pair]

open Reference

/-- Execute the actual load and store at the checked PCs. A failed store keeps
    the incoming memory, including all fields written before this pair. -/
theorem Pair.reference (q : Pair p) (getSrc : readByteView s q.source = .ok src)
    (getDst : readByteView s q.dest = .ok dst) (idx : readArg s (.reg q.index) = .ok i)
    (slot : q.value < s.size) (inside : i.toNat+q.layout.bytes ≤ src.length) (external : dst.external) :
    let w := src.wordAt m i.toNat q.layout
    let next := s.set! q.value (some (.word w))
    runOp policy s m (.byteLoad q.value q.source (.reg q.index) q.layout) = .ok ⟨true,next,m⟩ ∧
    runOp policy next m (.byteStore q.dest (.reg q.index) (.reg q.value) q.layout) =
      if i.toNat+q.layout.bytes ≤ dst.length then
        .ok ⟨true,next,CopyBytes.copyField src dst m i.toNat q.layout.bytes⟩ else .ok ⟨false,next,m⟩ := by
  let w := src.wordAt m i.toNat q.layout
  let next := s.set! q.value (some (.word w))
  have get : readByteView next q.dest = .ok dst := by
    simpa [next,readByteView,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,q.separate.2] using getDst
  have cursor : readArg next (.reg q.index) = .ok i := by
    simpa [next,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,q.separate.1] using idx
  have sample : readArg next (.reg q.value) = .ok w := by
    simp [next,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,slot,bind,Except.bind,pure,Except.pure]
  exact ⟨by simp [runOp,getSrc,idx,Nat.not_lt.mpr inside,bind,Except.bind,pure,Except.pure],
         CopyBytes.store_field src dst get cursor sample external⟩

/-- On the path established by the zero cursor and the bounded increment, the
    wrapping source operations implement the natural remaining-length schedule. -/
theorem remaining_test (length i width : UInt64) (ordered : i ≤ length) :
    IR.Cmp.le.eval width ((.sub : Bin).eval length i) = decide (i.toNat + width.toNat ≤ length.toNat) := by
  have h := UInt64.le_iff_toNat_le.mp ordered
  simp [IR.Cmp.eval,IR.Bin.eval,UInt64.le_iff_toNat_le,UInt64.toNat_sub_of_le _ _ ordered]
  omega

theorem increment_exact (i width length : UInt64) (fits : i.toNat+width.toNat ≤ length.toNat) :
    ((.add : Bin).eval i width).toNat = i.toNat+width.toNat := by
  simp [IR.Bin.eval,UInt64.toNat_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits (UInt64.toNat_lt _))]

end Vive.Core.CopyRuns
