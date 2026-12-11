-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Lemmas
import Vive.Surface.Elaboration.Problem
import ViveProofs.Effects.Generation.Relations

/-! The visible local declarations and the allowed source bindings stored by elaboration. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

abbrev Scope := List Token
abbrev Key := Nat × Nat
abbrev Origin := Key → Token → Prop

/-- Bindings are ordered from most recent to oldest, across the
    active lexical scopes. Leaving a scope restores the prior list. -/
def nearest (bs : Scope) (name : String) := bs.find? (fun t => t.text == name)

def introduces (r : Origin) (t : Token) := r t.toSite.key t

def refers (r : Origin) (bs : Scope) (t : Token) := ∀ token, nearest bs t.text = some token → r t.toSite.key token

def visible (q : Problem) (bs : Scope) := ∀ name : String, q.locals[name]?.map Local.token = nearest bs name

def accounted (r : Origin) (table : SiteMap Token) := ∀ k t, table[k]? = some t → r k t

structure Agrees (r : Origin) (bs : Scope) (q : Problem) : Prop where
  lookup : visible q bs
  sources : accounted r q.origins

theorem Agrees.nearest {q : Problem} (h : Agrees r bs q) (read : q.locals[k]? = some l) :
    Origins.nearest bs k = some l.token := by rw [←h.lookup,read];rfl

theorem cleared (r : Origin) (no : q.locals = ∅) (empty : q.origins = ∅) : Agrees r [] q := by
  constructor
  · simp [visible,no,nearest]
  · simp [accounted,empty]

theorem insert {k : Key} (prev : accounted r tab) (token_ : r k tok) : accounted r (tab.insert k tok) := by
  intro j t hit
  by_cases eq : k = j
  · subst j
    simp only [Std.HashMap.getElem?_insert_self,Option.some.injEq] at hit
    exact hit ▸ token_
  · exact prev j t (by simpa [Std.HashMap.getElem?_insert,eq] using hit)

theorem bind_locals {q z : Problem} (known : visible q bs) (l : Local)
    (put : z.locals = q.locals.insert l.token.text l) : visible z (l.token :: bs) := by
  intro name
  rw [put,Std.TreeMap.getElem?_insert]
  by_cases e : l.token.text = name
  · simp [nearest,e]
  · simp only [Std.compare_eq_iff_eq,e,↓reduceIte]
    simpa [nearest,e] using known name

def Flow (r : Origin) (start stop : Scope) (q z : Problem) := Agrees r start q → Agrees r stop z

abbrev Achieves (r start stop) (act : Solve α) := Relates (Flow r start stop) act
abbrev Checks (r bs) (act : Solve α) := Achieves r bs bs act

instance : Std.Refl (Flow r bs bs) := ⟨fun _ h => h⟩
instance : Trans (Flow r bs bs) (Flow r bs bs) (Flow r bs bs) := ⟨fun h g a => g (h a)⟩

theorem fixed {q z : Problem} (same : z.locals = q.locals) (orig : z.origins = q.origins) : Flow r bs bs q z := by
  intro a
  refine ⟨?_,orig ▸ a.sources⟩
  simpa only [visible,same] using a.lookup

theorem declared {q z : Problem} (l : Local) (put : z.locals = q.locals.insert l.token.text l)
    (mark : z.origins = q.origins.insert l.token.toSite.key l.token) (authored : introduces r l.token) :
    Flow r bs (l.token :: bs) q z := fun a => ⟨bind_locals a.lookup l put,mark ▸ insert a.sources authored⟩

end ViveProofs.Inference.Origins
