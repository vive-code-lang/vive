import Vive.Core.IR.Program

namespace Vive.Core.TableScans

/-- A literal table worker, at any declared width. -/
structure Lookup (p : CheckedProc) where
  table : WordTable
  ordinary : p.decl.nativeLeaf = none
  yes : Nat
  no : Nat
  load : p.code[0]? = some (.step (.lookup 0 table) yes no)
  hit : p.code[yes]? = some (.ret true)
  miss : p.code[no]? = some (.ret false)

def lookup? (p : CheckedProc) : Option (Lookup p) := do
  let [slot] := p.decl.args | none
  guard (slot.live && slot.ty == .word && p.code.size == 3 && p.decl.tabulate.isNone)
  match load : (p.code[0]? : Option Instr) with
  | some (IR.Instruction.step (Op.lookup 0 table) yes no) =>
    match ordinary : p.decl.nativeLeaf with
    | none =>
      match hit : p.code[yes]?, miss : p.code[no]? with
      | some (.ret true), some (.ret false) => some ⟨table,ordinary,yes,no,load,hit,miss⟩
      | _, _ => none
    | _ => none
  | _ => none

/-- A byte-scan replacement requires a lookup at byte width. -/
structure Accessor (p : CheckedProc) extends Lookup p where
  byteWidth : table.width = .u8

def accessor? (p : CheckedProc) : Option (Accessor p) := do
  let a ← lookup? p
  match width : a.table.width with
  | .u8 => some ⟨a,width⟩
  | _ => none

structure Plan where
  view : Nat
  cursor : Nat
  index : Nat
  limit : Arg
  actual : Nat
  expected : Nat
  accessor : String
  finish : Nat
  readNo : Nat
  tableNo : Nat
  different : Nat
  resultCopy : Option Nat

def Plan.written (p : Plan) := [p.cursor,p.index,p.actual,p.expected] ++ p.resultCopy.toList

/-- With every failure going straight to refusal and no published word written
    in the loop, a failed slice comparison can take the same terminal edge. -/
def Plan.terminal (plan : Plan) (p : CheckedProc) (observed : List Nat) : Bool :=
  observed.all (fun i => !plan.written.contains i) &&
    [plan.readNo,plan.tableNo,plan.different].all fun dst =>
      (p.code[dst]?).any fun | .ret false => true | _ => false

theorem Plan.terminal_preserves (plan : Plan) (h : plan.terminal p observed = true) (visible : slot ∈ observed) :
    slot ∉ plan.written := by
  intro written
  simp [Plan.terminal,List.all_eq_true] at h
  have keeps := h.1 slot visible
  simp [List.contains_iff_mem,written] at keeps

private def bump? (p : CheckedProc) (pc : Nat) : Option (Nat × Nat) := do
  let .step (.bin .add dst (.reg src) (.lit 1)) yes _ ← p.code[pc]? | none
  guard (dst == src)
  return (dst,yes)

/-- Recognize the original loop edges, including the order-independent pair of
    unit advances. The accessor itself is qualified against its checked body. -/
def find? (p : CheckedProc) (pc : Nat) : Option Plan := do
  let .step (.cmp .lt (.reg index) limit) read finish ← p.code[pc]? | none
  let .step (.byteLoad actual view (.reg cursor) .u8) prepare readNo ← p.code[read]? | none
  let .step (.set expected (.reg src)) invoke _ ← p.code[prepare]? | none
  let .step (.call accessor [] [arg] []) after tableNo ← p.code[invoke]? | none
  let (compare,copy) := match p.code[after]? with
    | some (.jump next) => (next,none)
    | some (.step (.set i (.reg r)) next _) => if r == expected then (next,some i) else (after,none)
    | _ => (after,none)
  let .step (.cmp .eq (.reg left) (.reg right)) next different ← p.code[compare]? | none
  let (one,second) ← bump? p next
  let (two,back) ← bump? p second
  let .jump head ← p.code[back]? | none
  let pair := fun a b x y : Nat => (a == x && b == y) || (a == y && b == x)
  let plan := ⟨view,cursor,index,limit,actual,expected,accessor,finish,readNo,tableNo,different,copy⟩
  guard (head == pc && src == index && arg == expected &&
    (pair left right actual expected || copy.any (pair left right actual)) &&
    pair one two cursor index && plan.written.Nodup && !plan.written.contains view &&
    !plan.written.any (fun i => limit == .reg i))
  return plan

/-- Compare a borrowed window with a literal byte table. Only automatic
    scalar scratch changes on the path to refusal. The table and all
    edges are recovered from the selected procedures. -/
structure Comparison (p : CheckedProc) where
  head : Nat
  scan : Plan
  found : find? p head = some scan
  terminal : scan.terminal p (List.range p.decl.args.length) = true
  getter : CheckedProc
  reader : Accessor getter

def Comparison.table (c : Comparison p) := c.reader.table

def comparison? (procs : Thunk (Std.HashMap String CheckedProc)) (p : CheckedProc) (pc : Nat) :
    Option (Comparison p) := do
  match found : find? p pc with
  | none => none
  | some scan =>
    if h : scan.terminal p (List.range p.decl.args.length) then
      guard ((p.decl.slots[scan.view]?).any (·.ty.isByteView))
      guard (scan.written.all fun i => (p.decl.slots[i]?).any fun s => s.ty == .word && s.placeHome.isNone)
      let q ← procs.get[scan.accessor]?
      return ⟨pc,scan,found,h,q,← accessor? q⟩
    none

/-- Byte-by-byte acceptance for the two suffixes at the current cursors. -/
def prefixMatches : List UInt8 → List UInt8 → Nat → Bool
  | _, _, 0 => true
  | x::xs, y::ys, n+1 => x == y && prefixMatches xs ys n
  | _, _, _+1 => false

theorem prefixMatches_iff (xs ys : List UInt8) (n : Nat) :
    prefixMatches xs ys n = true ↔ n ≤ xs.length ∧ n ≤ ys.length ∧ xs.take n = ys.take n := by
  induction n generalizing xs ys with
  | zero => simp [prefixMatches]
  | succ n ih =>
    cases xs <;> cases ys <;> simp [prefixMatches,ih,Nat.succ_le_succ_iff]
    constructor
    · rintro ⟨a,b,c,d⟩; exact ⟨b,c,a,d⟩
    · rintro ⟨a,b,c,d⟩; exact ⟨c,a,b,d⟩

end Vive.Core.TableScans
