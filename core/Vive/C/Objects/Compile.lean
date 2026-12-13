-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Parser
import Vive.C.Objects.Layout

namespace Vive.C.Objects
open Scalar (Expr Place)

inductive Context where
  | reborrow (shared : Bool)
  | whole (indirect : Bool) (range : StorageRange)
  | fill
  | window (element : Layout) (descriptor : String)
  | project (element : Layout) (descriptor : String)
  | read (element : Layout)
  | write (element : Layout) (source : Place)

private def nameOf : Place → String
  | .name x => x
  | .deref p | .field p _ => nameOf p

private def indexNames : Expr → Option (List String)
  | .load (.outer p) => some [nameOf p]
  | .cast .u64 x => indexNames x
  | .literal .u64 n => if n < 2^64 then some [] else none
  | _ => none

private def locals := ["valid","value","memcpy","size_t","uintptr_t","alignof","VV_LITERAL"]

private def forbidden (l : Layout) (g : Guard) (extra : List Place) : Option (List String) := do
  let vars := (g.view :: extra).map nameOf ++ (← indexNames g.index)
  guard (!vars.any (fun x => locals.contains x || l.name == x) && !locals.contains l.name)
  return locals ++ l.name :: vars

def Repeat.compile (avoid : List String) (f : Scope → α → Option (Script β)) (scope : Scope) :
    Repeat α → Option (Script β)
  | .once x => f scope x
  | .loop id n steps => do
    guard (!avoid.contains id && (scope.find id).isNone)
    let xs ← steps.attach.mapM fun s => s.val.compile avoid f (scope ++ [(id,n)])
    return .loop n (.many xs (fun x => x)) .done
termination_by s => sizeOf s
decreasing_by
  have := List.sizeOf_lt_of_mem s.property
  simp; omega

def Series.compile (avoid : List String) (f : Scope → α → Option (Script β)) (xs : Series α) :=
  (xs.mapM (Repeat.compile avoid f [])).map (fun ys => Script.many ys id)

def checks (no : String) (f : Scope → α → Option Checks) (avoid : List String) :
    Option (Validation α) → Option Checks
  | none => some .done
  | some v => do
    guard (v.failure == no)
    v.checks.compile avoid f

/-- A typed executable command. The controls and operands are
    recovered from the text. Copies and tests retain their symbolic
    loop indices until execution. -/
inductive Command where
  | reborrow (dst src : Place) (yes : String)
  | fill (dst src : Place) (count : Nat) (yes : String)
  | window (dst src : Place) (off count : Expr) (width alignment : Nat) (mode : Core.ObjectShape.OpenMode) (yes no : String)
  | project (dst : Place) (g : Guard) (width : Nat) (tests : Checks) (offset count : Nat) (yes : String)
  | read (dst : Place) (g : Guard) (width : Nat) (copies : Copies) (tests : Checks) (yes : String)
  | write (src : Place) (g : Guard) (width : Nat) (stage : Option Storage) (copies : Copies) (yes : String)
  deriving Repr, DecidableEq

/-- Resolve the member paths, transfer directions, sizeof and
    alignof operands, tests, binders, and both jump destinations. -/
def compile (ctx : Context) (f : Fragment) : Option Command := do
  match ctx,f with
  | .reborrow required,.reborrow dst src shared yes =>
    guard (shared == required)
    return .reborrow dst src yes
  | .whole indirect expected,.whole dst src range yes =>
    guard (range == expected)
    if !indirect then return .reborrow dst src yes
    let .deref ref := src | none
    return .reborrow dst ref yes
  | .fill,.fill dst src n yes => return .fill dst src n yes
  | .window l descriptor,.window dst src off count ty mode yes no =>
    guard (dst.type_ == descriptor && ty == l.name)
    return .window dst.dst src off count l.size l.alignment mode yes no
  | .project l descriptor,.project dst g validation addr count yes =>
    guard (dst.type_ == descriptor)
    let .member .root off ← addr.relative g l.name [] | none
    let avoid ← forbidden l g [dst.dst]
    let tests ← checks g.failure (Inspection.compile l g) avoid validation
    return .project dst.dst g l.size tests off count yes
  | .read l,.readLocal dst g ty copies yes =>
    guard (ty == l.name && !(← indexNames g.index).contains (nameOf dst))
    let avoid ← forbidden l g [dst]
    let copies ← copies.compile avoid (Move.compile l true ty g (.point value))
    return .read dst g l.size copies .done yes
  | .read l,.read dst g ty copies validation yes =>
    guard (ty == l.name)
    let avoid ← forbidden l g [dst]
    let copies ← copies.compile avoid (Move.compile l true "value" g value)
    let tests ← checks g.failure (Predicate.compile l) avoid validation
    return .read dst g l.size copies tests yes
  | .write l src,.write g temp moves yes =>
    let (base,stage) ← match temp with
      | some (ty,p) => do
        guard (ty == l.name && p == src)
        let storage ← Storage.named ty
        guard (storage.width == l.size)
        some (value,some storage)
      | none => some (Path.ofPlace src,none)
    let avoid ← forbidden l g [src]
    let copies ← moves.compile avoid (Move.compile l false l.name g base)
    return .write src g l.size stage copies yes
  | _,_ => none

def recover (ctx : Context) (text : String) := (Parser.parse text).bind (compile ctx)

theorem recovered (h : recover ctx text = some code) :
    ∃ tokens fragment, Scalar.Lexer.tokenize text = some tokens ∧ Parser.fragment tokens = some fragment ∧
      compile ctx fragment = some code := by
  obtain ⟨frag,parsed,ready⟩ := Option.bind_eq_some.mp h
  obtain ⟨ts,lexed,got⟩ := Option.bind_eq_some.mp parsed
  exact ⟨ts,frag,lexed,got,ready⟩

end Vive.C.Objects
