import Vive.Values.IR

namespace Vive.Values.TableScans

/-- Only a checked byte lookup with two immediate returns can stand in for the callee. -/
structure Accessor (p : CheckedProc) where
  table : WordTable
  byteWidth : table.width = .u8
  yes : Nat
  no : Nat
  load : p.code[0]? = some (.step (.lookup 0 table) yes no)
  hit : p.code[yes]? = some (.ret true)
  miss : p.code[no]? = some (.ret false)

def accessor? (p : CheckedProc) : Option (Accessor p) := do
  let [slot] := p.decl.args | none
  guard (slot.live && slot.ty == .word && p.code.size == 3 &&
    p.decl.foreignSymbol.isNone && p.decl.tabulate.isNone)
  match load : (p.code[0]? : Option Instr) with
  | some (IR.Instruction.step (Op.lookup 0 table) yes no) =>
    match w : table.width with
    | .u8 =>
      match hit : p.code[yes]?, miss : p.code[no]? with
      | some (.ret true), some (.ret false) => some ⟨table,w,yes,no,load,hit,miss⟩
      | _, _ => none
    | _ => none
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

def Plan.written (p : Plan) := [p.cursor,p.index,p.actual,p.expected]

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
  let .step (.call accessor [] [arg] []) compare tableNo ← p.code[invoke]? | none
  let .step (.cmp .eq (.reg left) (.reg right)) next different ← p.code[compare]? | none
  let (one,second) ← bump? p next
  let (two,back) ← bump? p second
  let .jump head ← p.code[back]? | none
  let pair := fun a b x y : Nat => (a == x && b == y) || (a == y && b == x)
  let plan := ⟨view,cursor,index,limit,actual,expected,accessor,finish,readNo,tableNo,different⟩
  guard (head == pc && src == index && arg == expected && pair left right actual expected &&
    pair one two cursor index && plan.written.Nodup && !plan.written.contains view &&
    !plan.written.any (fun i => limit == .reg i))
  return plan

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

end Vive.Values.TableScans
