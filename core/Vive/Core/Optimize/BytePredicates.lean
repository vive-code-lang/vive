import Vive.Core.Optimize.ByteScan
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.BytePredicates

abbrev Test := ByteScan.Test Arg

def Test.accepts (t : Test) (bound : UInt64) (byte : UInt8) : Bool :=
  t.acceptsWord bound byte.toUInt64

def Test.isAscii (t : Test) : Bool :=
  match t.cmp with
  | .lt => t.byteOnLeft && t.onTrue && t.bound == .lit 128
  | _ => false

theorem Test.ascii_accepts (t : Test) (ascii : t.isAscii = true) :
    t.accepts 128 byte = decide (byte.toUInt64 < 128) := by
  cases cmp : t.cmp <;> simp [isAscii,cmp] at ascii
  obtain ⟨⟨left,yes⟩,_⟩ := ascii
  simp [accepts,ByteScan.Test.acceptsWord,cmp,left,yes,IR.Cmp.eval]

def Test.flip (t : Test) : Test := {t with onTrue := !t.onTrue}

@[simp] theorem Test.flip_bound (t : Test) : t.flip.bound = t.bound := rfl

theorem Test.accepts_flip (t : Test) (key : UInt64) (byte : UInt8) :
    t.flip.accepts key byte = !t.accepts key byte := by
  let result := if t.byteOnLeft then t.cmp.eval byte.toUInt64 key else t.cmp.eval key byte.toUInt64
  change (result == !t.onTrue) = !(result == t.onTrue)
  cases result <;> cases t.onTrue <;> decide

/-- A chain of short-circuit checks on the same byte. -/
inductive Predicate where
  | atom (test : Test)
  | either (test : Test) (rest : Predicate)
  | both (test : Test) (rest : Predicate)

def Predicate.accepts (read : Arg → UInt64) (byte : UInt8) : Predicate → Bool
  | .atom t => t.accepts (read t.bound) byte
  | .either t rest => t.accepts (read t.bound) byte || rest.accepts read byte
  | .both t rest => t.accepts (read t.bound) byte && rest.accepts read byte

/-- The block reduction looks for any byte rejected by the original tests. -/
def Predicate.negate : Predicate → Predicate
  | .atom t => .atom t.flip
  | .either t rest => .both t.flip rest.negate
  | .both t rest => .either t.flip rest.negate

theorem Predicate.accepts_negate (p : Predicate) (read : Arg → UInt64) (byte : UInt8) :
    p.negate.accepts read byte = !p.accepts read byte := by
  induction p <;> simp_all [negate,accepts,Test.accepts_flip,Bool.not_or,Bool.not_and]

/-- A block's combined rejection bits are clear exactly when every byte passes. -/
theorem Predicate.fold_rejections (p : Predicate) (read : Arg → UInt64) (bytes : List UInt8) (seed : Bool) :
    bytes.foldl (fun mask b => mask || p.negate.accepts read b) seed =
      (seed || !(bytes.all (p.accepts read))) := by
  induction bytes generalizing seed with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons,List.all_cons]
    rw [ih]
    simp [accepts_negate,Bool.not_and,Bool.or_assoc]

def Predicate.bounds : Predicate → List Arg
  | .atom t => [t.bound]
  | .either t rest | .both t rest => t.bound :: rest.bounds

def Predicate.repeated? : Predicate → Option Arg
  | .atom ⟨.eq,bound,_,true⟩ => some bound
  | _ => none

theorem Predicate.repeated_eq (read : Arg → UInt64) (p : Predicate) (byte : UInt8)
    (uniform : p.repeated? = some bound) : p.accepts read byte = (byte.toUInt64 == read bound) := by
  cases p with
  | both | either => simp [repeated?] at uniform
  | atom t =>
    rcases t with ⟨cmp,x,side,yes⟩
    cases cmp <;> cases yes <;> simp [repeated?] at uniform
    subst x
    cases side <;> simp [accepts,Test.accepts,ByteScan.Test.acceptsWord,IR.Cmp.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact eq_comm

def Predicate.isAscii : Predicate → Bool
  | .atom t => t.isAscii
  | _ => false

/-- A uniform rejecting edge may be taken directly. With multiple targets,
    the scalar comparison at the first differing byte selects the actual edge. -/
inductive Rejections where
  | one (pc : Nat)
  | distinct
  deriving DecidableEq

def Rejections.add (exits : Rejections) (pc : Nat) : Rejections :=
  match exits with
  | .one first => if first == pc then exits else .distinct
  | .distinct => .distinct

theorem Rejections.add_one (exits : Rejections) (uniform : exits.add pc = .one dst) :
    exits = .one dst ∧ pc = dst := by
  cases exits with
  | distinct => simp [add] at uniform
  | one first =>
    by_cases same : first = pc <;> simp_all [add]

structure Plan where
  view : Nat
  cursor : Nat
  value : Nat
  limit : Arg
  predicate : Predicate
  finish : Nat
  short : Nat
  rejections : Rejections
  unchanged : (limit :: predicate.bounds).all (fun a => a != .reg cursor && a != .reg value) = true

/-- A word scan replaces the whole test only if a differing byte leaves
    the loop. A second character class may still accept it. -/
def Plan.byteRun? (s : Plan) (region : Option Loops.Region) : Option (Arg × Nat) := do
  let key ← s.predicate.repeated?
  let .one miss := s.rejections | none
  let loop ← region
  guard (!loop.contains miss)
  return (key, miss)

theorem Plan.keeps_operand (s : Plan) (operand : a ∈ s.limit :: s.predicate.bounds)
    (written : i = s.cursor ∨ i = s.value) : a ≠ .reg i := by
  have keeps := List.all_eq_true.mp s.unchanged a operand
  simp only [Bool.and_eq_true] at keeps
  rcases written with rfl | rfl
  · simpa using keeps.1
  · simpa using keeps.2

private def advances (p : CheckedProc) (pc cursor head : Nat) : Bool := Id.run do
  let some back := ByteScan.bump? p cursor pc | return false
  return back == head || (p.code[back]?).any (fun | .jump target => target == head | _ => false)

private inductive Edge where
  | advance
  | compare (pc : Nat)
  | exit (pc : Nat)

private def edge (p : CheckedProc) (cursor value head pc : Nat) : Edge :=
  if advances p pc cursor head then .advance
  else if (ByteScan.testAt? p pc value).isSome then .compare pc
  else .exit pc

/-- One decision can accept or reject immediately and delegate its other
    outcome to the next comparison. -/
private def combine (test : Test) (yes no : Edge) (following : Nat → Option (Predicate × Rejections)) :
    Option (Predicate × Rejections) := do
  match yes,no with
  | .advance,.exit miss => return (.atom test,.one miss)
  | .advance,.compare next =>
    let (rest,miss) ← following next
    return (.either test rest,miss)
  | .exit finish,.compare next =>
    let (rest,miss) ← following next
    return (.both test.flip rest,miss.add finish)
  | _,_ => none

private def chain (p : CheckedProc) (cursor value head pc : Nat) : Nat → Option (Predicate × Rejections)
  | 0 => none
  | fuel+1 => do
    let (test,yes,no) ← ByteScan.testAt? p pc value
    let left := edge p cursor value head yes
    let right := edge p cursor value head no
    let following := fun next => if pc < next then chain p cursor value head next fuel else none
    combine test left right following <|> combine (Test.flip test) right left following

/-- Follow the original read, comparisons, and unit advance from the loop head.
    A read failure and a comparison failure can have different successors. -/
def plan? (p : CheckedProc) (s : ByteScan.Source) : Option Plan := do
  guard (s.strict && s.readOnly)
  let (predicate,rejections) ← chain p s.cursor s.value s.head s.next p.code.size
  if fixed : (s.limit :: predicate.bounds).all (fun a => a != .reg s.cursor && a != .reg s.value) = true then
    return ⟨s.view,s.cursor,s.value,s.limit,predicate,s.finish,s.short,rejections,fixed⟩
  none

/-- When both failures return immediately and neither changed slot is visible,
    a slice predicate can refuse directly on a mismatch or a short view. -/
def Plan.terminal (s : Plan) (p : CheckedProc) (observed : List Nat) (reject : Nat) :=
  !observed.contains s.cursor && !observed.contains s.value &&
    [s.short,reject].all (fun dst => (p.code[dst]?).any (fun | .ret false => true | _ => false))

theorem Plan.terminal_preserves (s : Plan) (terminal : s.terminal p observed reject = true) (read : i ∈ observed) :
    i ≠ s.cursor ∧ i ≠ s.value := by
  simp only [Plan.terminal,Bool.and_eq_true,Bool.not_eq_true'] at terminal
  have live : observed.contains i = true := List.contains_iff_mem.mpr read
  constructor <;> intro same <;> subst i
  · exact Bool.false_ne_true (terminal.1.1.symm.trans live)
  · exact Bool.false_ne_true (terminal.1.2.symm.trans live)

inductive Result where
  | complete (cursor : Nat) (last : UInt64)
  | mismatch (cursor : Nat) (value : UInt8)
  deriving DecidableEq

/-- The source updates the loaded word before testing it, and advances only
    after acceptance. A short input can therefore expose the last match. -/
def walk (predicate : Predicate) (read : Arg → UInt64) (start : Nat) (previous : UInt64) : List UInt8 → Result
  | [] => .complete start previous
  | byte :: rest => if predicate.accepts read byte then walk predicate read (start+1) byte.toUInt64 rest else .mismatch start byte

theorem matched (predicate : Predicate) (read : Arg → UInt64) (bytes : List UInt8) (all : bytes.all (predicate.accepts read) = true) :
    walk predicate read start previous bytes =
      .complete (start+bytes.length) ((bytes.getLast?.map UInt8.toUInt64).getD previous) := by
  induction bytes generalizing start previous with
  | nil => simp [walk]
  | cons b rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    rw [walk,if_pos all.1,ih all.2]
    cases rest <;> simp [List.getLast?_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem first_mismatch (predicate : Predicate) (read : Arg → UInt64) (earlier : List UInt8)
    (all : earlier.all (predicate.accepts read) = true) (miss : predicate.accepts read byte = false) :
    walk predicate read start previous (earlier ++ byte :: tail) = .mismatch (start+earlier.length) byte := by
  induction earlier generalizing start previous with
  | nil => simp [walk,miss]
  | cons b rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    simp [walk,all.1,ih all.2,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- After skipping a fitted accepted prefix the scalar continuation receives
    the same cursor and loaded word, regardless of how it routes a mismatch. -/
theorem resume (predicate : Predicate) (read : Arg → UInt64) (earlier : List UInt8)
    (all : earlier.all (predicate.accepts read) = true) :
    walk predicate read start previous (earlier ++ rest) =
      walk predicate read (start + earlier.length) ((earlier.getLast?.map UInt8.toUInt64).getD previous) rest := by
  induction earlier generalizing start previous with
  | nil => simp
  | cons b tail ih =>
    simp only [List.all_cons,Bool.and_eq_true] at all
    simp only [List.cons_append,walk,if_pos all.1,ih all.2]
    cases tail <;> simp [List.getLast?_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Whole matching blocks and the matching part of the next block contribute
    exactly their lengths to the original first-mismatch position. -/
theorem grouped_mismatch (predicate : Predicate) (read : Arg → UInt64) (blocks : List (List UInt8)) (part : List UInt8)
    (good : ∀ xs ∈ blocks, xs.all (predicate.accepts read) = true) (last : part.all (predicate.accepts read) = true) (miss : predicate.accepts read byte = false) :
    walk predicate read start previous (blocks.flatten ++ part ++ byte :: tail) =
      .mismatch (start + blocks.flatten.length + part.length) byte := by
  have flat : blocks.flatten.all (predicate.accepts read) = true := by
    apply List.all_eq_true.mpr
    intro b present
    obtain ⟨xs,member,inside⟩ := List.mem_flatten.mp present
    exact List.all_eq_true.mp (good xs member) b inside
  have all : (blocks.flatten ++ part).all (predicate.accepts read) = true := by simp [List.all_append,flat,last]
  simpa [Nat.add_assoc] using first_mismatch predicate read (blocks.flatten ++ part) all miss (start := start) (previous := previous) (tail := tail)

end Vive.Core.BytePredicates
