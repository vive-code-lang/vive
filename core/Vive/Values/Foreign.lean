import Vive.Identifier
import Vive.Values.IR

namespace Vive.Values

namespace Foreign

/-- Foreign procedures and host destructors are named directly in generated C11. -/
def isCSymbol (name : String) : Bool :=
  let keywords := ["auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int",
    "long", "register", "restrict", "return", "short", "signed", "sizeof", "static",
    "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while",
    "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary",
    "_Noreturn", "_Static_assert", "_Thread_local"]
  Identifier.valid name && !keywords.contains name

/-- Private providers take word values and owned word buffers by value.
Vacant slots point to staged outputs of the declared type. -/
inductive Param where
  | wordIn | wordOut | bufferIn | bufferOut
  deriving BEq, Repr

def param (s : Slot) : Param :=
  if s.ty == .buf .word then (if s.live then .bufferIn else .bufferOut)
  else (if s.live then .wordIn else .wordOut)

/-- A whole-buffer transfer changes custody on success. Ordinary refusal
preserves its entry occupancy and a retained input keeps its original descriptor. -/
def transfersOnSuccess (d : Proc) (s : Slot) : Bool :=
  s.ty != .buf .word || (d.liveOnExit true s == !s.live && d.liveOnExit false s == s.live)

theorem word_buffer_exits (d : Proc) (s : Slot) (h : s.ty = .buf .word) :
    transfersOnSuccess d s = true ↔
    d.liveOnExit true s = !s.live ∧ d.liveOnExit false s = s.live := by
  simp [transfersOnSuccess, h]

/-- The C wrapper stages every vacant output and copies only values promised on
    the exit the provider actually takes. -/
def exitWrites (d : Proc) (staged : List (Slot × Nat)) (ok : Bool) :=
  staged.filter fun (s, _) => d.liveOnExit ok s

theorem mem_exitWrites {d : Proc} {ok : Bool} {s : Slot} {i : Nat} :
    (s, i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔
    d.args[i]? = some s ∧ s.live = false ∧ s.name ∈ (if ok then d.yes else d.no) := by
  simp [exitWrites, vacantParams, Proc.liveOnExit, List.mem_filter, List.mk_mem_zipIdx_iff_getElem?,
    and_assoc, and_left_comm, and_comm]

/-- A vacant buffer output is copied from staging exactly on the successful
foreign exit. A refusing provider cannot publish its staged descriptor. -/
theorem buffer_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (buffer : s.ty = .buf .word) (vacant : s.live = false)
    (admitted : transfersOnSuccess d s = true) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  obtain ⟨yes,no⟩ := (word_buffer_exits d s buffer).mp admitted
  rw [mem_exitWrites]
  cases ok <;> simp_all [Proc.liveOnExit]

/-- Writes form a subsequence of the declaration order, so each formal index
    occurs at most once, even when an unchecked exit repeats a name. -/
theorem writeIndices_sublist (d : Proc) (ok : Bool) :
    ((exitWrites d (vacantParams d.args.zipIdx) ok).map Prod.snd).Sublist (List.range d.args.length) := by
  have sub : (exitWrites d (vacantParams d.args.zipIdx) ok).Sublist d.args.zipIdx :=
    List.filter_sublist.trans List.filter_sublist
  simpa [List.range_eq_range'] using sub.map Prod.snd

theorem writeIndices_nodup (d : Proc) (ok : Bool) :
    ((exitWrites d (vacantParams d.args.zipIdx) ok).map Prod.snd).Nodup :=
  (writeIndices_sublist d ok).nodup List.nodup_range

/-- A word passed to a trusted leaf by value and kept live on either ordinary exit. -/
def retainedInput (d : Proc) (i : Nat) : Bool :=
  d.foreignSymbol.isSome && (d.args[i]?).any fun s =>
    s.live && s.ty == .word && d.liveOnExit true s && d.liveOnExit false s

end Foreign

private def untrustedBinding (trusted : List String) (leaf : CheckedProc) : Option (String × String) :=
  leaf.decl.foreignSymbol.bind fun symbol =>
    if trusted.contains leaf.decl.origin then none else some (leaf.decl.origin, symbol)

/-- Only the host can grant native authority to a declaring module. Source
    imports and calls do not grant that authority to their dependencies. -/
def checkForeignOrigins (p : Checked) (trusted : List String) : Result Unit :=
  match p.procs.findSome? (untrustedBinding trusted) with
  | none => .ok ()
  | some (origin, symbol) => .error s!"foreign symbol '{symbol}' requires host trust for declaring module '{origin}'"

private theorem untrustedBinding_none (trusted : List String) (leaf : CheckedProc) :
    untrustedBinding trusted leaf = none ↔
    ∀ symbol, leaf.decl.foreignSymbol = some symbol → leaf.decl.origin ∈ trusted := by
  cases binding : leaf.decl.foreignSymbol <;> by_cases granted : leaf.decl.origin ∈ trusted <;>
    simp [untrustedBinding, binding, granted]

theorem checkForeignOrigins_iff (p : Checked) (trusted : List String) :
    checkForeignOrigins p trusted = .ok () ↔
    ∀ leaf ∈ p.procs, ∀ symbol, leaf.decl.foreignSymbol = some symbol → leaf.decl.origin ∈ trusted := by
  have all : checkForeignOrigins p trusted = .ok () ↔
      p.procs.findSome? (untrustedBinding trusted) = none := by
    cases h : p.procs.findSome? (untrustedBinding trusted) with
    | none => simp [checkForeignOrigins, h]
    | some pair => cases pair; simp [checkForeignOrigins, h]
  rw [all, List.findSome?_eq_none_iff]
  simp only [untrustedBinding_none]

end Vive.Values
