-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Inference.Index

/-! The physical inference catalog indexed by declaration identity,
    exported name, parameter identity, host and host field. Where
    multiple declarations write a binding the final write wins. -/
namespace ViveProofs.CoreSyntax.Layouts.Index
open Vive.Frontend.Layouts
open Vive.Source (Declaration Procedure Module)

def definition (file : String) (d : Declaration) :=
  d.procedure.toList.map fun p => (siteOf file p.name,p)

def public_ (file : String) (d : Declaration) :=
  if d.isPrivate then [] else (definition file d).map fun (site,_) => (site.2,site)

def annotations (file : String) (d : Declaration) :=
  (definition file d).flatMap fun (site,p) => p.frame.formals.filterMap (formalType? site p.frame.declaredType)

def hosts (_ : String) (d : Declaration) : List (String × Unit) :=
  match d.words with
  | "host" :: name :: _ => [(name,())]
  | _ => []

def fields (_ : String) (d : Declaration) : List (String × String) :=
  match d.words with
  | "host" :: name :: fs => fs.filterMap (hostField? name)
  | _ => []

private theorem host_tables (c : Catalog) (words : List String) :
    (c.host words).declarations = c.declarations ∧ (c.host words).publicNames = c.publicNames ∧
    (c.host words).signatures = c.signatures := by
  unfold Catalog.host
  split <;> simp

private theorem host_updates (file : String) (c : Catalog) (d : Declaration) :
    (c.declare file d).hostFields = (c.host d.words).hostFields ∧
    (c.declare file d).hostNames = (c.host d.words).hostNames := by
  unfold Catalog.declare
  split <;> simp

private theorem put (file : String) (c : Catalog) (d : Declaration) :
    (c.declare file d).declarations = c.declarations.insertMany (definition file d) ∧
    (c.declare file d).publicNames = c.publicNames.insertMany (public_ file d) ∧
    (c.declare file d).signatures = c.signatures.insertMany (annotations file d) := by
  cases p : d.procedure <;> cases priv : d.isPrivate <;>
    simp [Catalog.declare,annotations,public_,definition,p,priv,host_tables,Std.HashMap.insertMany_cons]

theorem declarations (ms : List Module) (k : Site) :
    (catalog ms).declarations[k]? = latest (bindings ms definition) k := by
  apply observes Catalog.declare definition (·.declarations[k]?) k ms {} _ (by simp)
  intro f d c
  dsimp only
  rw [(put f c d).1,lookup_many]

theorem publicNames (ms : List Module) (k : String) :
    (catalog ms).publicNames[k]? = latest (bindings ms public_) k := by
  apply observes Catalog.declare public_ (·.publicNames[k]?) k ms {} _ (by simp)
  intro f d c
  dsimp only
  rw [(put f c d).2.1,lookup_many]

theorem signatures (ms : List Module) (k : SlotId) :
    (catalog ms).signatures[k]? = latest (bindings ms annotations) k := by
  apply observes Catalog.declare annotations (·.signatures[k]?) k ms {} _ (by simp)
  intro f d c
  dsimp only
  rw [(put f c d).2.2,lookup_many]

theorem hostFields (ms : List Module) (k : String) :
    (catalog ms).hostFields[k]? = latest (bindings ms fields) k := by
  apply observes Catalog.declare fields (·.hostFields[k]?) k ms {} _ (by simp)
  intro f d c
  dsimp only
  rw [(host_updates f c d).1]
  simp only [Catalog.host,fields]
  generalize d.words = ws
  split <;> simp_all [lookup_many,latest]

private def mark (b : Bool) : Option Unit := if b then some () else none
private def checked (k : String) (c : Catalog) := mark (c.hostNames.contains k)

private theorem checked_hosts (ms : List Module) (k : String) :
    checked k (catalog ms) = latest (bindings ms hosts) k := by
  apply observes Catalog.declare hosts (checked k) k ms {} _ (by simp [checked,mark])
  intro f d c
  unfold checked
  rw [(host_updates f c d).2]
  simp only [Catalog.host,hosts]
  generalize d.words = ws
  split
  · rename_i name fs
    by_cases ok : k = name
    · subst k
      simp [latest,mark]
    · simp [latest,Std.HashSet.contains_insert,Ne.symm ok,List.lookup_cons,show (k == name) = false by simpa,
        show (name == k) = false by simpa using Ne.symm ok]
  · simp_all [latest]

theorem hostNames (ms : List Module) (k : String) :
    (catalog ms).hostNames.contains k ↔ (k,()) ∈ bindings ms hosts := by
  have eq := congrArg Option.isSome (checked_hosts ms k)
  have set : (checked k (catalog ms)).isSome = (catalog ms).hostNames.contains k := by
    unfold checked mark
    split <;> simp_all
  rw [set] at eq
  rw [eq,latest,List.lookup_isSome_iff]
  simp
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩

end ViveProofs.CoreSyntax.Layouts.Index

