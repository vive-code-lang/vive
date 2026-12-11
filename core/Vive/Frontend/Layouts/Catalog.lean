-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.ResultTypes
import Vive.Source.Syntax
import Vive.Frontend.Layouts.Propagation

/-! Collect the declaration-level evidence for inferring bare physical
    types. Callers can use signatures in the same file and exported
    signatures in other files. -/
namespace Vive.Frontend.Layouts
open Source (Declaration Procedure Formal Module splitFields)

structure Catalog where
  declarations : Std.HashMap Site Procedure := {}
  publicNames : Std.HashMap String Site := {}
  signatures : Facts := {}
  hostFields : Std.HashMap String String := {}
  hostNames : Std.HashSet String := {}

def siteOf (path name : String) : Site := (path,(name.splitOn "<").head!)

def Catalog.target? (c : Catalog) (path name : String) : Option Site :=
  let localSite := siteOf path name
  if c.declarations.contains localSite then some localSite else c.publicNames[localSite.2]?

def hostField? (host field : String) : Option (String × String) :=
  match splitFields field ':' with
  | [member,ty] => some (host ++ "." ++ member,ty)
  | _ => none

@[inline] def formalType? (site : Site) (typeOf : Formal → Option String) (f : Formal) : Option Job :=
  (typeOf f).map (((site,f.name), ·))

def Catalog.host (c : Catalog) (words : List String) : Catalog :=
  match words with
  | "host" :: name :: fields =>
    {c with hostNames := c.hostNames.insert name, hostFields := c.hostFields.insertMany (fields.filterMap (hostField? name))}
  | _ => c

def Catalog.declare (path : String) (c : Catalog) (d : Declaration) : Catalog :=
  let c := c.host d.words
  match d.procedure with
  | none => c
  | some p =>
    let site := siteOf path p.name
    let slots := p.frame.withTypes fun typeOf => p.frame.formals.filterMap (formalType? site typeOf)
    {c with declarations := c.declarations.insert site p,
            publicNames := if d.isPrivate then c.publicNames else c.publicNames.insert site.2 site,
            signatures := c.signatures.insertMany slots}

def foldDeclarations (modules : List Module) (visit : String → α → Declaration → α) (init : α) :=
  modules.foldl (fun s m => m.declarations.foldl (visit (m.file.getD "")) s) init

def catalog (modules : List Module) := foldDeclarations modules Catalog.declare {}

end Vive.Frontend.Layouts

