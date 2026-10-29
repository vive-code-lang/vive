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

/-- Private providers take live words and whole buffer descriptors by value.
    Vacant slots point to staged outputs of the declared type. -/
inductive Param where
  | wordIn | wordOut | bufferIn | bufferOut | readBytes | writeBytes
  deriving BEq, Repr

def param (s : Slot) : Param :=
  match s.ty with
  | .buf _ => if s.live then .bufferIn else .bufferOut
  | .bytes => .readBytes
  | .mutbytes => .writeBytes
  | _ => if s.live then .wordIn else .wordOut

/-- A foreign byte view borrows the caller's storage for the duration of the call. -/
def checkedParam (d : Proc) (s : Slot) : Result Param := do
  if s.ty.isByteView then
    unless d.foreignMode == .noescape do throw "foreign byte views require noescape"
    unless s.live && d.liveOnExit true s && d.liveOnExit false s do
      throw "foreign byte inputs must remain live on both exits"
  else if d.foreignMode == .noescape && s.ty != .word then
    throw "noescape leaves admit only words or byte views"
  return param s

theorem writable_view_admission (d : Proc) (s : Slot) (ty : s.ty = .mutbytes) :
    checkedParam d s = .ok .writeBytes ↔
      d.foreignMode = .noescape ∧ s.live = true ∧
      d.liveOnExit true s = true ∧ d.liveOnExit false s = true := by
  cases m : d.foreignMode <;> cases l : s.live <;> cases y : d.liveOnExit true s <;>
    cases n : d.liveOnExit false s <;>
    simp [checkedParam, param, Ty.isByteView, ty, m, l, y, n] <;>
    first | rfl | exact fun impossible => nomatch impossible

/-- A whole-buffer transfer changes custody on success. Ordinary refusal
preserves its entry occupancy and a retained input keeps its original descriptor. -/
def transfersOnSuccess (d : Proc) (s : Slot) : Bool :=
  match s.ty with
  | .buf _ => d.liveOnExit true s == !s.live && d.liveOnExit false s == s.live
  | _ => true

/-- All buffer slots of a parametric provider carry the same element type. At specialization
    the single variable becomes the concrete element; ordinary word-buffer providers keep their ABI. -/
private def transportShape (d : Proc) : Bool := Id.run do
  let elements := d.args.filterMap fun s => match s.ty with | .buf t => some t | _ => none
  let first :: rest := elements | return false
  unless rest.all (· == first) && d.args.all (fun s => s.ty == .word || (s.ty matches .buf _)) do return false
  match d.params with
  | [] => return true
  | [name] => return first == .var name
  | _ => return false

/-- Check the declaration and transfer rules for a foreign leaf. -/
def checkDeclaration (d : Proc) (symbol : String) : Result Unit := do
  let declaration := d.isPrivate && d.keyParams.isEmpty && d.orderParams.isEmpty &&
    d.locals.isEmpty && d.labels.isEmpty && d.body.isEmpty && d.tabulate.isNone && d.byteMap.isNone
  if d.foreignMode == .transport then
    unless declaration && !d.floatFamily && transportShape d do
      throw "descriptor transfer requires private words and whole buffers with one common element type"
  else if d.foreignMode == .noescape then
    unless declaration && d.params.isEmpty do
      throw "noescape leaves must be private, non-generic declarations without a body"
    for s in d.args do
      discard <| checkedParam d s
  else unless declaration && d.params.isEmpty && d.args.all (fun s => s.ty == .word || s.ty == .buf .word) do
    if d.args.any (·.ty.isByteView) then throw "foreign byte views require noescape"
    throw "foreign leaves must be private, non-generic declarations of words or owned word buffers without a body"
  unless d.args.all (transfersOnSuccess d) do
    let kind := if d.foreignMode == .transport then "transported buffer" else "foreign word buffer"
    throw s!"a {kind} must transfer on success and keep its entry occupancy on refusal"
  unless isCSymbol symbol do
    throw "foreign symbol must be an ASCII C identifier, not a C keyword"

theorem descriptor_exits (d : Proc) (s : Slot) (h : s.ty = .buf elem) :
    transfersOnSuccess d s = true ↔
    d.liveOnExit true s = !s.live ∧ d.liveOnExit false s = s.live := by
  simp [transfersOnSuccess, h]

theorem word_buffer_exits (d : Proc) (s : Slot) (h : s.ty = .buf .word) :
    transfersOnSuccess d s = true ↔
    d.liveOnExit true s = !s.live ∧ d.liveOnExit false s = s.live := by
  exact descriptor_exits d s h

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
theorem descriptor_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (buffer : s.ty = .buf elem) (vacant : s.live = false)
    (admitted : transfersOnSuccess d s = true) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  obtain ⟨yes,no⟩ := (descriptor_exits d s buffer).mp admitted
  rw [mem_exitWrites]
  cases ok <;> simp_all [Proc.liveOnExit]

theorem buffer_output_publication {d : Proc} {s : Slot} {i : Nat}
    (atArg : d.args[i]? = some s) (buffer : s.ty = .buf .word) (vacant : s.live = false)
    (admitted : transfersOnSuccess d s = true) (ok : Bool) :
    (s,i) ∈ exitWrites d (vacantParams d.args.zipIdx) ok ↔ ok = true := by
  exact descriptor_output_publication atArg buffer vacant admitted ok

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
