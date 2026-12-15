-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Partition.Plan
import Vive.Core.Native.ObjectC.Machine.Integers
import Vive.Core.Native.ScalarC.Words
import Vive.C.Objects.Group.Bindings
import Vive.Core.Native.ObjectC.Locals.Stability

namespace Vive.Core.Native.ObjectC.Partition
open Machine (Scope)
open Reference.ObjectCodec (parts)
open C.Objects.Group (Statement)

abbrev maps (l : Layout) (field offset : Nat) :=
  ((.scalar .boolean,offset),field) ∈ (parts l.shape).zip l.slots

/-- The transfer reads the bytes occupied by a logical field that
    remains in its C parent while the record is unpacked. -/
abbrev member (ctx : Scope) (row : Layout) (src dst : Nat) (x : C.Objects.Locals.Source)
    (width : Nat) (k : Option C.Objects.Storage) :=
  x.slot = row.owner ∧ x.indirect = false ∧ dst < ctx.vars.length ∧
  ∃ e ∈ (parts row.shape).zip row.slots, e.2 = src ∧ e.1.2 = x.offset ∧
    ctx.kind dst = Locals.target e.1.1 ∧ width = e.1.1.layout.size ∧ k = stage e.1.1

abbrev element (ctx : Scope) (phase : Option Layout) (slot : Nat) (x : C.Objects.Locals.Source)
    (count : Nat) (t : ObjectShape) :=
  (slot = x.slot ∧ x.offset = 0 ∧ Locals.Parent ctx x (.array count t)) ∨
  ∃ row ∈ phase.toList, x.slot = row.owner ∧ x.indirect = false ∧ ((.array count t,x.offset),slot) ∈ (parts row.shape).zip row.slots

/-- These fields have their own C cells. A whole member transfer
    preserves pinned slots and does not open an inline partition. -/
abbrev words (ctx : Scope) (p : Plan) (pc y : Nat) (pins : List Nat) (move : C.Mapped.Body.ProductMove) :=
  ctx.kind move.object = .words move.fields.length ∧ (∀ i ∈ move.fields, ctx.kind i = .number Machine.wide) ∧
    (∀ i ∈ move.writes, i ∉ pins) ∧ phase p pc = none ∧ phase p y = none

inductive Rule (ctx : Scope) (p : Plan) (pc : Nat) (pins : List Nat) : Core.Op → Nat → Statement → Prop where
  | project (root : ctx.kind i = .words n) (bound : j < n) (dst : ctx.kind d = .number Machine.wide)
      (free : Locals.free pins (some d)) (next : retains ctx p pc (.step (.scalar d (.project i ⟨false,[j]⟩)) y y)) :
      Rule ctx p pc pins (.scalar d (.project i ⟨false,[j]⟩)) y (.product ⟨false,i,[d],j⟩ (C.label y))
  | store (ok : words ctx p pc y pins ⟨true,i,ids,0⟩) :
      Rule ctx p pc pins (.pack i ids) y (.product ⟨true,i,ids,0⟩ (C.label y))
  | load (ok : words ctx p pc y pins ⟨false,i,ids,0⟩) :
      Rule ctx p pc pins (.unpack i ids) y (.product ⟨false,i,ids,0⟩ (C.label y))
  | unpack (row : Layout) (decl : valid ctx row) (free : phase p pc = none) (opened : phase p y = some row) :
      Rule ctx p pc pins (.unpack row.owner row.slots) y (.atom (.jump (C.label y)))
  | pack (row : Layout) (decl : valid ctx row) (open_ : phase p pc = some row) (closed : phase p y = none) :
      Rule ctx p pc pins (.pack row.owner row.slots) y (.atom (.jump (C.label y)))
  | read (row : Layout) (hit : phase p pc = some row) (site : member ctx row src dst x w k)
      (free : Locals.free pins (some dst)) (next : retains ctx p pc (.step (.scalar dst (.copy src)) y y)) :
      Rule ctx p pc pins (.scalar dst (.copy src)) y (.local_ (.copy dst x w k (C.label y)))
  | flag (row : Layout) (decl : valid ctx row) (open_ : phase p pc = some row) (next : phase p y = some row)
      (edit : row.owner ∉ pins) (slot : maps row field off) :
      Rule ctx p pc pins (.scalar field (.boolSet b)) y (.local_ (.flagField row.owner off b (C.label y)))
  | word (copy : Rule ctx p pc pins (.scalar dst (.copy src)) y stmt) :
      Rule ctx p pc pins (.set dst (.reg src)) y stmt

private def aggregate (ctx : Scope) (p : Plan) (pc : Nat) (pins : List Nat) (y : Nat) :
    (op : Core.Op) → (stmt : Statement) → Option (PLift (Rule ctx p pc pins op y stmt))
  | .scalar d (.project i ⟨false,[j]⟩),.product move next =>
    match root : ctx.kind i with
    | .words n =>
      if h : move = ⟨false,i,[d],j⟩ ∧ next = C.label y ∧ j < n ∧ ctx.kind d = .number Machine.wide ∧
          Locals.free pins (some d) ∧ retains ctx p pc (.step (.scalar d (.project i ⟨false,[j]⟩)) y y) then
        some ⟨by obtain ⟨rfl,rfl,hit,dst,free,keep⟩ := h; exact .project root hit dst free keep⟩
      else none
    | _ => none
  | .pack i ids,.product move next =>
    if h : move = ⟨true,i,ids,0⟩ ∧ next = C.label y ∧ words ctx p pc y pins move then
      some ⟨by obtain ⟨rfl,rfl,ok⟩ := h; exact .store ok⟩
    else none
  | .unpack i ids,.product move next =>
    if h : move = ⟨false,i,ids,0⟩ ∧ next = C.label y ∧ words ctx p pc y pins move then
      some ⟨by obtain ⟨rfl,rfl,ok⟩ := h; exact .load ok⟩
    else none
  | .unpack i fields,.atom (.jump label) =>
    (phase p y).pbind fun row hit =>
      if ok : valid ctx row ∧ phase p pc = none ∧ row.owner = i ∧ row.slots = fields ∧ C.label y = label then
        some ⟨by obtain ⟨yes,no,rfl,rfl,rfl⟩ := ok; exact .unpack row yes no hit⟩
      else none
  | .pack i fields,.atom (.jump label) =>
    (phase p pc).pbind fun row hit =>
      if ok : valid ctx row ∧ phase p y = none ∧ row.owner = i ∧ row.slots = fields ∧ C.label y = label then
        some ⟨by obtain ⟨yes,no,rfl,rfl,rfl⟩ := ok; exact .pack row yes hit no⟩
      else none
  | .scalar d (.copy src),.local_ (.copy i x w k label) =>
    (phase p pc).pbind fun row hit =>
      if h : member ctx row src d x w k ∧ Locals.free pins (some d) ∧
          retains ctx p pc (.step (.scalar d (.copy src)) y y) ∧ d = i ∧ C.label y = label then
        some ⟨by obtain ⟨where_,free,next,rfl,rfl⟩ := h; exact .read row hit where_ free next⟩
      else none
  | .scalar field (.boolSet b),.local_ (.flagField owner off value next) =>
    (phase p pc).pbind fun row hit =>
      if h : valid ctx row ∧ phase p y = some row ∧ row.owner ∉ pins ∧ maps row field off ∧
          row.owner = owner ∧ b = value ∧ C.label y = next then
        some ⟨by obtain ⟨ok,more,free,match_,rfl,rfl,rfl⟩ := h; exact .flag row ok hit more free match_⟩
      else none
  | _,_ => none

def check (ctx : Scope) (p : Plan) (pc : Nat) (pins : List Nat) (y : Nat)
    (op : Core.Op) (stmt : Statement) : Option (PLift (Rule ctx p pc pins op y stmt)) :=
  match op with
  | .set d (.reg src) => (aggregate ctx p pc pins y (.scalar d (.copy src)) stmt).map fun ok => ⟨.word ok.down⟩
  | op => aggregate ctx p pc pins y op stmt

open C.Objects.Locals (Member)

def homes (ctx : Scope) (slot : Nat) (x : Member) : ScalarC.Homes :=
  ⟨fun i => if i = slot then some x.place else ctx.home i, fun _ => false⟩

abbrev position (row : Layout) (slot : Nat) (x : Member) :=
  row.owner = x.home.slot ∧ ∃ e ∈ (parts row.shape).zip row.slots,
    e.2 = slot ∧ e.1.2 = x.home.offset ∧ stage e.1.1 = some (.integer x.rep)

abbrev destination (p : Plan) (pins : List Nat) (y n : Nat) (row : Layout) (dst : Nat) (x : Member) (domain : IntDomain) :=
  x.writing ∧ x.rep = domain.rep ∧ phase p y = some row ∧ phase p n = some row ∧
    row.owner ∉ pins ∧ position row dst x

abbrev source (ctx : Scope) (row : Layout) (slot d : Nat) (x : Member) (domain : IntDomain) :=
  ¬x.writing ∧ ctx.cell (.integer domain.rep) d ∧ Machine.mutable ctx d ∧ position row slot x

abbrev operand (ctx : Scope) (f : Member) (d : Nat) (src target : IntRep) (x : Arg) :=
  ctx.integer src x ∨ (x = .reg d ∧ target = f.rep)

abbrev inputs (ctx : Scope) (d : Nat) (f : Member) (op : IntOp) (a b : Arg) :=
  ScalarC.Workers.ValidDomain op.dst ∧ operand ctx f d op.src op.src a ∧
    operand ctx f d (ctx.rightStorage op b) op.rightRep b

inductive Calculation (ctx : Scope) (slot d : Nat) (op : IntOp) (a b : Arg) (y n : Nat) (x : Member) (f : C.Scalar.Fragment) : Prop where
  | checked (same : op.fn == .cast ∨ op.src = op.dst.rep)
      (cert : ScalarC.Certificate (homes ctx slot x) op a b d (C.label y) (C.label n) (some f))
  | plain (plain : ScalarC.Plain.Compatible op)
      (cert : ScalarC.Plain.Certificate (homes ctx slot x) op a b d (C.label y) (some f))

def calculate (ctx : Scope) (slot d : Nat) (op : IntOp) (a b : Arg) (y n : Nat) (x : Member) (f : C.Scalar.Fragment) :
    Option (PLift (Calculation ctx slot d op a b y n x f)) := do
  let h := homes ctx slot x
  if f.declarations.isEmpty then
    if ok : ScalarC.Plain.Compatible op then
      return ⟨.plain ok (← ScalarC.Plain.certify? h op a b d (C.label y) (some f))⟩
    else none
  else if same : op.fn == .cast ∨ op.src = op.dst.rep then
    return ⟨.checked same (← ScalarC.certify? h op a b d (C.label y) (C.label n) (some f))⟩
  else none

open ScalarC.Workers (Formula Rendered)

def wordHomes (ctx : Scope) (slot : Nat) (x : Member) : ScalarC.Homes :=
  ⟨fun i => if i = slot then some x.place else ctx.address i,fun _ => false⟩

def fieldSlot? (row : Layout) (x : Member) :=
  ((parts row.shape).zip row.slots).findSome? fun (part,i) =>
    if part.2 == x.home.offset then some i else none

inductive MemberUpdate (ctx : Scope) (q : CheckedProc) (pc slot d y n : Nat) (x : Member) :
    IntDomain → Core.Op → C.Scalar.Fragment → Prop where
  | integer (types : inputs ctx slot x op a b) (valid : Calculation ctx slot d op a b y n x f) :
      MemberUpdate ctx q pc slot d y n x op.dst (.scalar d (.integer op a b)) f
  | word (form : Formula) (wide : x.rep = IntDomain.word.rep)
      (target : (homes ctx slot x).place d = some dst)
      (expr : Rendered q pc (wordHomes ctx slot x) (wordHomes ctx slot x) form rhs) :
      MemberUpdate ctx q pc slot d y n x .word (form.source d) ⟨[],[.assign (.outer dst) rhs],C.label y⟩

theorem MemberUpdate.writes (step_ : MemberUpdate ctx q pc slot d yes no f domain action body) :
    Machine.writesSlot action = some d := by
  cases step_ with
  | integer => rfl
  | word form => cases form <;> rfl

def test (ctx : Scope) (slot : Nat) (x : Member) (cmp : Cmp) (a b : Arg) (y n : Nat) : Option C.Scalar.Fragment := do
  let h := wordHomes ctx slot x
  let cond := ScalarC.Workers.compare cmp (← h.arg a) (← h.arg b)
  return ⟨[],[.branch cond (C.label y)],C.label n⟩

end Vive.Core.Native.ObjectC.Partition
