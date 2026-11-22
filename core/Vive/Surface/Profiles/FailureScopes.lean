-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Profiles.Facts
import Lean.Data.Json

namespace Vive.Surface.Profiles.FailureScopes

structure Profile where
  markedOwners : Nat := 0
  usesCount : Bool := false
  loopScope : Bool := false
  moduleScope : Bool := false
  experimental : Bool := false
  publicAdmission : Bool := false
  terminalSharing : Bool := false
  deriving Inhabited

def Profile.marked (p : Profile) := p.markedOwners != 0

private def flag (features : Lean.Json) (name : String) :=
  (features.getObjValAs? Bool name).toOption.getD false

/-- Scope reports describe authored syntax. Typed custody and finalizer
    compatibility are checked at each marked acquisition and failure exit. -/
def admitGraph (g : Graph) (features : Lean.Json) : Except String Profile := do
  let loops := flag features "experimental_loops"
  let sharing := flag features "terminal_sharing"
  if sharing && !loops then
    let u := g.units[0]!
    u.fail u.source.name.toSite "S_SCOPE" "terminal sharing requires the standalone internal loop probe"
  let mut markedOwners := 0
  let mut loopScope := false
  let mut usesCount := false
  for u in g.units do
    for f in u.functions do
      usesCount := usesCount || f.facts.count.isSome
      if f.facts.markers == 0 then continue
      markedOwners := markedOwners + f.facts.markers
      loopScope := loopScope || f.facts.loop
  if markedOwners == 0 then return {}
  let moduleScope := g.units.size != 1
  let experimental := if moduleScope then flag features "experimental_module_failure_scopes"
    else loops || flag features "experimental_failure_scopes"
  return {markedOwners,usesCount,loopScope,moduleScope,experimental,publicAdmission := !experimental,
          terminalSharing := (loopScope && !experimental) || sharing}

end Vive.Surface.Profiles.FailureScopes
