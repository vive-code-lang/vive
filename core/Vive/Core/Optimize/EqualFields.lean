import Vive.Core.Optimize.PatternSteps
import Vive.Core.Optimize.LiveOut

namespace Vive.Core.EqualFields

structure Bound where
  tested ::
  first : Arg
  second : Option Arg

def Bound.limits (b : Bound) := b.first :: b.second.toList

/-- Branches of the original byte comparison, in unsigned byte order. -/
structure OrderExits where
  less : Nat
  greater : Nat

def Pair (x y a b : Nat) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

instance : Decidable (Pair x y a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- The equality edge uses a single comparison or two opposite order tests. -/
inductive Test (p : CheckedProc) (pc a b finish : Nat) where
  | equal (x y other : Nat) (pair : Pair x y a b)
      (hit : p.code[pc]? = some (.step (.cmp .eq (.reg x) (.reg y)) finish other))
  | ordered (x y less next greater : Nat) (pair : Pair x y a b)
      (first : p.code[pc]? = some (.step (.cmp .lt (.reg x) (.reg y)) less next))
      (second : p.code[next]? = some (.step (.cmp .lt (.reg y) (.reg x)) greater finish))

private def test? (p : CheckedProc) (pc a b : Nat) : Option ((finish : Nat) × Test p pc a b finish) :=
  match first : p.code[pc]? with
  | some (.step (.cmp .eq (.reg x) (.reg y)) yes no) =>
    if h : Pair x y a b then some ⟨yes,.equal x y no h first⟩ else none
  | some (.step (.cmp .lt (.reg x) (.reg y)) yes no) =>
    match second : p.code[no]? with
    | some (.step (.cmp .lt (.reg u) (.reg v)) greater finish) =>
      if h : Pair x y a b ∧ u = y ∧ v = x then
        some ⟨finish,.ordered x y yes no greater h.1 first
          (by simpa only [h.2.1,h.2.2] using second)⟩
      else none
    | _ => none
  | _ => none

inductive Guard (p : CheckedProc) (pc index : Nat) (limit : Arg) (body : Nat) where
  | below (other : Nat) (hit : p.code[pc]? = some (.step (.cmp .lt (.reg index) limit) body other))
  | reversed (other : Nat) (hit : p.code[pc]? = some (.step (.cmp .le limit (.reg index)) other body))
  | unlessEqual (other : Nat) (hit : p.code[pc]? = some (.step (.cmp .eq (.reg index) limit) other body))

private def guard? (p : CheckedProc) (pc index : Nat) :
    Option ((cap : Arg) × (body : Nat) × Guard p pc index cap body) :=
  match hit : p.code[pc]? with
  | some (.step (.cmp .lt (.reg i) cap) body other) =>
    if h : i = index then some ⟨cap,body,.below other (by simpa only [h] using hit)⟩ else none
  | some (.step (.cmp .le cap (.reg i)) other body) =>
    if h : i = index then some ⟨cap,body,.reversed other (by simpa only [h] using hit)⟩ else none
  | some (.step (.cmp .eq (.reg i) cap) other body) =>
    if h : i = index then some ⟨cap,body,.unlessEqual other (by simpa only [h] using hit)⟩ else none
  | _ => none

/-- Forwarding a range index can leave one jump before the reads.
    A second bound instead reaches them through its own guard. -/
structure Header (p : CheckedProc) (head body index : Nat) (bound : Bound) where
  mid : Nat
  first : Guard p head index bound.first mid
  follow : match bound.second with
    | none => p.DirectOrJump mid body
    | some cap => Nonempty (Guard p mid index cap body)

private def header? (p : CheckedProc) (head body index : Nat) :
    Option ((bound : Bound) × Header p head body index bound) := do
  let ⟨cap,mid,first⟩ ← guard? p head index
  let ⟨pc,link⟩ := p.followJump mid
  if h : pc = body then return ⟨⟨cap,none⟩,mid,first,h ▸ link⟩
  let ⟨other,next,second⟩ ← guard? p mid index
  if back : next = body then return ⟨⟨cap,some other⟩,mid,first,⟨back ▸ second⟩⟩
  else none

structure Reads (p : CheckedProc) (pc : Nat) where
  left : Nat
  right : Nat
  index : Nat
  a : Nat
  b : Nat
  next : Nat
  compare : Nat
  firstNo : Nat
  secondNo : Nat
  first : p.code[pc]? = some (.step (.byteLoad a left (.reg index) .u8) next firstNo)
  second : p.code[next]? = some (.step (.byteLoad b right (.reg index) .u8) compare secondNo)
  indexStable : a ≠ index
  rightStable : a ≠ right

private def reads? (p : CheckedProc) (pc : Nat) : Option (Reads p pc) := do
  let ⟨.step (.byteLoad a left (.reg index) .u8) next firstNo, first⟩ ← p.instruction? pc | none
  let ⟨.step (.byteLoad b right (.reg j) .u8) compare secondNo, second⟩ ← p.instruction? next | none
  if h : j = index ∧ a ≠ index ∧ a ≠ right then
    return ⟨left,right,index,a,b,next,compare,firstNo,secondNo,first,
      by simpa only [h.1] using second,h.2.1,h.2.2⟩
  none

def Reads.written (r : Reads p pc) := [r.index,r.a,r.b]

private def stable (r : Reads p pc) (bound : Bound) : Bool :=
  let written := r.written
  written.Nodup && !written.contains r.left && !written.contains r.right &&
    bound.limits.all fun limit => !written.any fun k => limit == .reg k

abbrev stepLimit := (UInt64.size-2).toUInt64

/-- The only optional test before the increment excludes the last word. -/
abbrev Check (p : CheckedProc) (index pc inc : Nat) :=
  pc = inc ∨ ∃ no, p.code[pc]? = some (.step (.cmp .le (.reg index) (.lit stepLimit)) inc no)

private def beforeInc (p : CheckedProc) (index pc : Nat) : {inc // Check p index pc inc} :=
  match hit : p.code[pc]? with
  | some (.step (.cmp .le (.reg i) (.lit k)) yes no) =>
    if h : i = index ∧ k = stepLimit then ⟨yes,.inr ⟨no,by simpa [h.1,h.2] using hit⟩⟩
    else ⟨pc,.inl rfl⟩
  | _ => ⟨pc,.inl rfl⟩

structure Latch (p : CheckedProc) (pc : Nat) (r : Reads p pc) where
  gate : Nat
  inc : Nat
  back : Nat
  head : Nat
  failure : Nat
  bound : Bound
  onEqual : Test p r.compare r.a r.b gate
  check : Check p r.index gate inc
  bump : p.code[inc]? = some (.step (.bin .add r.index (.reg r.index) (.lit 1)) back failure)
  jump : p.code[back]? = some (.jump head)
  header : Header p head pc r.index bound
  preserves : stable r bound = true

theorem Latch.readsDisjoint (l : Latch p pc r) : r.a ≠ r.b ∧ r.b ≠ r.index := by
  constructor <;> intro same <;> have h := l.preserves <;>
    simp [stable,Reads.written,List.nodup_cons,same] at h

theorem Latch.keepsViews (l : Latch p pc r) (written : k ∈ r.written) :
    k ≠ r.left ∧ k ≠ r.right := by
  constructor <;> intro same <;> subst k <;> have h := l.preserves <;>
    simp [stable,List.contains_iff_mem,written] at h

theorem Latch.keepsLimit (l : Latch p pc r) (written : k ∈ r.written)
    (limit : cap ∈ l.bound.limits) : cap ≠ .reg k := by
  intro same
  have h := l.preserves
  simp [stable,List.any_eq_true] at h
  exact h.2 cap limit k written same

private def latch? (p : CheckedProc) (pc : Nat) (r : Reads p pc) : Option (Latch p pc r) := do
  let ⟨gate,edge⟩ ← test? p r.compare r.a r.b
  let ⟨inc,check⟩ := beforeInc p r.index gate
  let ⟨.step (.bin .add dst (.reg i) (.lit 1)) back failure,bump⟩ ← p.instruction? inc | none
  let ⟨.jump head,jump⟩ ← p.instruction? back | none
  let ⟨bound,header⟩ ← header? p head pc r.index
  if shape : dst = r.index ∧ i = r.index then
    if saved : stable r bound then
      return ⟨gate,inc,back,head,failure,bound,edge,check,
        by simpa only [shape.1,shape.2] using bump,jump,header,saved⟩
  none

structure Loop (p : CheckedProc) (pc : Nat) where
  reads : Reads p pc
  latch : Latch p pc reads

/-- A mismatch exit assigns literal words and returns. Its control flow and
    writes are independent of every local value on entry. -/
inductive LiteralExit (p : CheckedProc) : Nat → Type where
  | ret (hit : p.code[pc]? = some (.ret ok)) : LiteralExit p pc
  | jump (hit : p.code[pc]? = some (.jump next)) (rest : LiteralExit p next) : LiteralExit p pc
  | set (hit : p.code[pc]? = some (.step (.set dst (.lit word)) next no))
      (rest : LiteralExit p next) : LiteralExit p pc

private def literalExit? (p : CheckedProc) (pc : Nat) : Nat → Option (LiteralExit p pc)
  | 0 => none
  | n+1 =>
    match hit : p.code[pc]? with
    | some (.ret _) => some (.ret hit)
    | some (.jump next) => (literalExit? p next n).map (.jump hit)
    | some (.step (.set _ (.lit _)) next _) => (literalExit? p next n).map (.set hit)
    | _ => none

def Test.exits (test : Test p pc a b finish) : OrderExits :=
  match test with
  | .equal _ _ other .. => ⟨other,other⟩
  | .ordered x _ yes _ greater .. =>
    if x == a then ⟨yes,greater⟩ else ⟨greater,yes⟩

def Guard.stop : Guard p pc index cap body → Nat
  | .below other _ | .reversed other _ | .unlessEqual other _ => other

/-- The first loop guard returns through a literal exit at its upper bound. -/
structure LimitExit (p : CheckedProc) (head index : Nat) (bound : Bound) where
  limit : Arg
  member : limit ∈ bound.limits
  body : Nat
  test : Guard p head index limit body
  terminal : LiteralExit p test.stop

private def Header.limitExit? (h : Header p head body index bound) : Option (LimitExit p head index bound) := do
  let exit ← literalExit? p h.first.stop p.code.size
  return ⟨bound.first,by simp [Bound.limits],_,h.first,exit⟩

/-- A fully covered byte scan whose two outcomes return through literal assignments. -/
structure Plan (p : CheckedProc) (head : Nat) where
  pc : Nat
  loop : Loop p pc
  header : loop.latch.head = head
  locals : ∀ slot ∈ loop.reads.written, p.decl.args.length ≤ slot
  sameExit : loop.latch.onEqual.exits.less = loop.latch.onEqual.exits.greater
  mismatch : LiteralExit p loop.latch.onEqual.exits.less
  finish : LimitExit p loop.latch.head loop.reads.index loop.latch.bound

/-- The equal-prefix loop has a reusable continuation even when its stop
    observes the index or the last two bytes, or takes arbitrary checked code. -/
structure Prefix (p : CheckedProc) (head : Nat) where
  pc : Nat
  loop : Loop p pc
  header : loop.latch.head = head

def prefix? (p : CheckedProc) (head next : Nat) : Option (Prefix p head) := do
  let pc := match p.code[next]? with
    | some (.jump body) | some (.step (.cmp .lt ..) body _)
    | some (.step (.cmp .le ..) _ body) | some (.step (.cmp .eq ..) _ body) => body
    | _ => next
  let reads ← reads? p pc
  let latch ← latch? p pc reads
  let loop : Loop p pc := ⟨reads,latch⟩
  if h : loop.latch.head = head then return ⟨pc,loop,h⟩ else none

private def Header.singleStop? (h : Header p head body index bound) : Option Nat :=
  if bound.second.isNone then some h.first.stop else none

structure Order extends OrderExits where
  done_ : Option Nat

/-- A comparison suffices when neither mismatch exit needs the index or
    sample. On equality a live value can be restored at the fitted end. -/
def Prefix.order? (s : Prefix p head) : Option Order := do
  let r := s.loop.reads
  let latch := s.loop.latch
  let exits := latch.onEqual.exits
  let exits := if exits.less != exits.greater then exits else
    match p.code[exits.less]! with
    | .step (.cmp cmp (.reg a) (.reg b)) yes no =>
      if cmp matches .eq then exits else
      if a == r.a && b == r.b then ⟨yes,no⟩ else if a == r.b && b == r.a then ⟨no,yes⟩ else exits
    | _ => exits
  let hidden := fun i => Optimizer.hiddenAt p i r.written
  guard (hidden exits.less && (exits.less == exits.greater || hidden exits.greater))
  return ⟨exits,latch.header.singleStop?.filter hidden⟩

def Prefix.terminal? (s : Prefix p head) : Option (Plan p head) := do
  let loop := s.loop
  if h : loop.latch.onEqual.exits.less = loop.latch.onEqual.exits.greater ∧
      ∀ slot ∈ loop.reads.written, p.decl.args.length ≤ slot then
    let mismatch ← literalExit? p loop.latch.onEqual.exits.less p.code.size
    let finish ← loop.latch.header.limitExit?
    return ⟨s.pc,loop,s.header,h.2,h.1,mismatch,finish⟩
  else none

end Vive.Core.EqualFields
