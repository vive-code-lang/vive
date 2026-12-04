-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Chart
import ViveProofs.Inference.Bodies.Conversions.Language

/-! An occurrence contributes its local type to the chart
    and its operand types to the ordered requirements.
    Successive writes at the same source key follow
    ordinary lexical order. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open Finalization (Chart Key SiteTypes Bindings)
abbrev Registry := String → Option Contract

structure Catalog where
  domains : Conversions.Targets
  procedures : Registry

def withDomains (dest : Conversions.Targets) (reg : Registry) : Catalog := ⟨dest,reg⟩

instance : Coe Registry Catalog := ⟨withDomains (fun _ => none)⟩

@[ext] structure Marks where
  sites : SiteTypes
  bindings : Bindings
  stored : Std.HashSet Key

def blank : Marks := ⟨fun _ => none,fun _ => none,{}⟩

/-- The part of a type derivation that identifies source occurrences. -/
structure Receipt where
  operands : List Ty
  write : Marks → Marks

def skip : Receipt := ⟨[],id⟩

instance : Append Receipt := ⟨fun a b => ⟨a.operands ++ b.operands,b.write ∘ a.write⟩⟩

@[simp] theorem needs (x y : Receipt) : (x ++ y).operands = x.operands ++ y.operands := rfl
@[simp] theorem apply (x y : Receipt) (m) : (x ++ y).write m = y.write (x.write m) := rfl

@[simp] theorem skip_left (x : Receipt) : skip ++ x = x := rfl

@[simp] theorem skip_right (x : Receipt) : x ++ skip = x := by
  change Receipt.mk (x.operands ++ []) x.write = x
  rw [List.append_nil]

theorem assoc (x y z : Receipt) : (x ++ y) ++ z = x ++ (y ++ z) := by
  change Receipt.mk ((x.operands ++ y.operands) ++ z.operands) _ = Receipt.mk (x.operands ++ (y.operands ++ z.operands)) _
  rw [List.append_assoc]
  rfl

def insert (tbl : Key → Option α) (key : Key) (value : α) := fun i => if i = key then some value else tbl i
def record (site : Site) (t : Ty) (target : Option CallTarget := none) : Receipt :=
  ⟨[],fun m => {m with sites := insert m.sites site.key (t,target)}⟩
def label (tok : Token) (t : Ty) : Receipt := ⟨[],fun m => {m with bindings := insert m.bindings tok.toSite.key t}⟩
def save (e : Expr) : Receipt := ⟨[],fun m => {m with stored := m.stored.insert e.site.key}⟩
def demand (t : Ty) : Receipt := ⟨[t],id⟩

theorem overwrite (tok : Token) (t u : Ty) : label tok u ++ label tok t = label tok t := by
  have twice (b : Bindings) (k : Key) : insert (insert b k u) k t = insert b k t := by
    funext i
    by_cases eq : i = k <;> simp [insert,eq]
  change Receipt.mk [] (fun m => {m with bindings := insert (insert m.bindings _ u) _ t}) = _
  simp only [twice]
  rfl

def reference (t : Token) (ty : Ty) := label t ty ++ record t.toSite ty
def proc (t : Token) (ty : Ty) := record t.toSite ty (some (.procedure t.text))
def conversion (n : Token) (dest t : Ty) := demand t ++ record n.toSite dest (some (.convert dest))

def unaryTail (t : Token) (ty : Ty) := (if t.text = "!" then skip else demand ty) ++ record t.toSite ty

def logic (t : Token) := t.text == "&&" || t.text == "||"
def wrapping (t : Token) := ["+%","-%","*%"].contains t.text

def binaryTail (t : Token) (arg out : Ty) :=
  (if logic t then skip else demand arg ++ if wrapping t then demand arg else skip) ++ record t.toSite out

end ViveProofs.Inference.Bodies.Occurrences
