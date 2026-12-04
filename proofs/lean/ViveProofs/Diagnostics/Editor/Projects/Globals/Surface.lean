-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Index

/-! A file-private declaration in the retained parser stream takes precedence at its own original token. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Surface (Decl)
open Lean.Lsp (Location)

abbrev Locals := Std.HashMap String String

def mine (t : Locals) (k : String) (d : Decl) := t.contains k && d.name.text == k

def authored (t : Locals) (k : String) (ds : List Decl) := ds.reverse.find? (mine t k)

def address (doc : Document) (d : Decl) := doc.atSpan (declarationSite doc d)

@[simp] theorem declared (doc : Document) (d : Decl) : (declaration doc d).location = some (address doc d) := rfl

def recognize (i : Index) (k : String) (dest : Option Location) := ∀ loc, dest = some loc → focus i k = some loc

private def install (doc : Document) (t : Locals) (d : Decl) (i : Index) : Index :=
  let idx := i.noteBody d
  if t.contains d.name.text || !idx.globals.contains d.name.text then idx.add d.name.text (declaration doc d) else idx

private theorem present (hit : focus i k = some loc) : i.globals.contains k := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some.mp hit
  simp [Std.HashMap.contains_eq_isSome_getElem?,read]

private theorem inserted (i : Index) : focus (i.add k sym) k = sym.location := by
  simp [focus,Index.add,Std.HashMap.getElem?_insert_self]

private theorem put {doc : Document} {t : Locals} {d : Decl} (old : recognize i k fallback) :
    recognize (install doc t d i) k (if mine t k d then some (address doc d) else fallback) := by
  intro loc which
  by_cases name_ : d.name.text = k
  · by_cases owner : t.contains k
    · have as_ : address doc d = loc := by simpa [mine,owner,name_] using which
      simp [install,owner,name_,inserted,as_]
    · have same : focus (i.noteBody d) k = some loc := by rw [body];exact old _ (by simpa [mine,owner] using which)
      simpa [install,owner,name_,present same] using same
  have prev := old _ (by simpa [mine,name_] using which)
  unfold install
  dsimp only
  split
  · rw [add _ (fun h => (name_ h).elim),body]
    exact prev
  · rwa [body]

def visit (doc : Document) (t : Locals) (d : Decl) (i : Index) : Id (ForInStep Index) :=
  let idx := i.noteBody d
  if t.contains d.name.text || !idx.globals.contains d.name.text then .yield (idx.add d.name.text (declaration doc d)) else .yield idx

def scanned (doc : Document) (t : Locals) (ds : List Decl) (i : Index) := forIn ds i (visit doc t)

private theorem visit_eq : visit doc t d i = .yield (install doc t d i) := by
  unfold visit install
  dsimp only
  split <;> rfl

private theorem scan_cons : scanned doc t (d::ds) idx = scanned doc t ds (install doc t d idx) := by
  unfold scanned
  rw [List.forIn_cons,visit_eq]
  rfl

def target (doc : Document) (t : Locals) (key : String) (ds : List Decl) := (authored t key ds).map (address doc)

private theorem appended : (target doc t k (d :: ds) <|> fallback) =
    (target doc t k ds <|> (if mine t k d then some (address doc d) else fallback)) := by
  unfold target authored
  rw [List.reverse_cons,List.find?_append]
  cases ds.reverse.find? (mine t k) <;> cases m : mine t k d <;> simp [m]

theorem inherited (ds : List Decl) (start : recognize i k fallback) :
    recognize (scanned doc t ds i) k (target doc t k ds <|> fallback) := by
  induction ds generalizing i fallback with
  | nil => exact start
  | cons d ds ih => rw [scan_cons,appended];exact ih (put start)

end Projects.Globals

end ViveProofs.Diagnostics.Editor
