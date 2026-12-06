import Vive.Core.IR.Program

/-! A same-view byte scan may read its earlier writes. Match every successful
    instruction and successor in the loop; the native guard separately checks
    the direction and complete extents before substituting a snapshot move. -/
namespace Vive.Core.ByteMoveRuns

inductive Direction where | forward | backward
  deriving DecidableEq, Inhabited

private inductive Action where
  | inc (i : Nat) | dec (i : Nat)
  | read (v data i : Nat) | write (data i v : Nat)
  deriving DecidableEq, Inhabited

private def Action.op : Action → Op
  | .inc i => .bin .add i (.reg i) (.lit 1)
  | .dec i => .bin .sub i (.reg i) (.lit 1)
  | .read v d i => .byteLoad v d (.reg i) .u8
  | .write d i v => .byteStore d (.reg i) (.reg v) .u8

private def decode : (op : Op) → Option {a : Action // a.op = op}
  | .bin .add d (.reg s) (.lit n) =>
    if h : d = s ∧ n = 1 then some ⟨.inc d, by simp [Action.op,h.1,h.2]⟩ else none
  | .bin .sub d (.reg s) (.lit n) =>
    if h : d = s ∧ n = 1 then some ⟨.dec d, by simp [Action.op,h.1,h.2]⟩ else none
  | .byteLoad v data (.reg i) .u8 => some ⟨.read v data i,rfl⟩
  | .byteStore data (.reg i) (.reg v) .u8 => some ⟨.write data i v,rfl⟩
  | _ => none

private def Edge (p : CheckedProc) (fromPC toPC : Nat) :=
  fromPC = toPC ∨ p.code[fromPC]? = some (.jump toPC)

private def target (p : CheckedProc) (pc : Nat) : {j // Edge p pc j} :=
  match atPC : p.code[pc]? with
  | some (.jump dst) => ⟨dst,Or.inr atPC⟩
  | _ => ⟨pc,Or.inl rfl⟩

private inductive Path (p : CheckedProc) : Nat → List Action → Nat → Prop where
  | done : Path p pc [] pc
  | step (edge : Edge p pc j) (hit : p.code[j]? = some (.step a.op yes no))
      (rest : Path p yes steps last) : Path p pc (a::steps) last

private structure Seen (p : CheckedProc) (pc : Nat) where
  actions : List Action
  last : Nat
  path : Path p pc actions last

private def trace (p : CheckedProc) (pc : Nat) : Nat → Option (Seen p pc)
  | 0 => some ⟨[],pc,.done⟩
  | n+1 => do
    let j := target p pc
    match h : p.code[j.val]? with
    | some (.step op yes _) =>
      let a ← decode op
      let more ← trace p yes n
      return ⟨a.val :: more.actions,more.last,.step j.property (a.property.symm ▸ h) more.path⟩
    | _ => none

structure Scan where
  direction : Direction
  data : Nat
  src : Nat
  dst : Nat
  left : Nat
  value : Nat

private def Scan.actions (s : Scan) : List Action :=
  let rw := [.read s.value s.data s.src, .write s.data s.dst s.value]
  match s.direction with
  | .forward => rw ++ [.inc s.src,.inc s.dst,.dec s.left]
  | .backward => [.dec s.src,.dec s.dst] ++ rw ++ [.dec s.left]

private def candidate (left : Nat) : List Action → Option Scan
  | [.read v data a,.write _ b _,.inc _,.inc _,.dec _] =>
    some ⟨.forward,data,a,b,left,v⟩
  | [.dec a,.dec b,.read v data _,.write ..,.dec _] =>
    some ⟨.backward,data,a,b,left,v⟩
  | _ => none

/-- Every register comes from the checked instructions. All five actions and
    the back edge are witnessed, and the four live words cannot coincide. -/
structure Loop (p : CheckedProc) (head : Nat) extends Scan where
  finish : Nat
  first : Nat
  last : Nat
  test : p.code[head]? = some (.step (.cmp .eq (.reg left) (.lit 0)) finish first)
  private path : Path p first toScan.actions last
  private back : Edge p last head
  distinct : [data,src,dst,left,value].Nodup
  private mutableView : (p.decl.slots[data]?).any (·.ty.byteCarrier == .mutbytes) = true

def find? (p : CheckedProc) (head : Nat) : Option (Loop p head) := do
  match test : p.code[head]? with
  | some (.step (.cmp .eq (.reg left) (.lit z)) finish first) =>
    if hz : z = 0 then
      let seen ← trace p first 5
      let scan ← candidate left seen.actions
      let last := target p seen.last
      if h : scan.left = left ∧ seen.actions = scan.actions ∧ last.val = head ∧
          [scan.data,scan.src,scan.dst,scan.left,scan.value].Nodup ∧
          (p.decl.slots[scan.data]?).any (·.ty.byteCarrier == .mutbytes) = true then
        return ⟨scan, finish, first, seen.last, by simpa [hz,h.1] using test,
          h.2.1 ▸ seen.path, h.2.2.1 ▸ last.property, h.2.2.2.1, h.2.2.2.2⟩
      else none
    else none
  | _ => none

end Vive.Core.ByteMoveRuns
