-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Transport
import ViveProofs.Signatures

/-! A successful compact query over a package's emitted logical
    interface reports its public bounds at qualified source names. -/
namespace ViveProofs.Effects.Package.Transport
open Vive.Surface.Package
open Vive.Surface.Driver (SignatureInfo)
open ViveProofs.Json (field?)
open Lean (toJson)

private theorem listing (t : Json.Tree.Tree Lean.Json) :
    jsonPairs (.obj t) = .ok (Json.Tree.entries t).reverse := by
  have fold (xs ys : Json.Fields) : xs.foldl (fun s p => p::s) ys = xs.reverse ++ ys := by
    induction xs generalizing ys <;> simp_all
  unfold jsonPairs
  change Except.ok (t.fold _ _) = _
  rw [Json.Tree.fold]
  simp [fold]

theorem present (read : jsonPairs logical = .ok pairs) (key : field? logical k = some v) : (k,v) ∈ pairs := by
  cases logical <;> try contradiction
  rw [listing] at read
  cases Except.ok.inj read
  rw [Json.field_obj] at key
  exact List.mem_reverse.mpr (Json.Tree.find_mem _ key)

def compact (names : List String) : Option Lean.Json := if names.isEmpty then none else some (toJson names)

theorem compact_fields (r : SignatureInfo) :
    field? r.report "name" = some (.str r.name) ∧ field? r.report "effects" = compact r.effects := by
  unfold SignatureInfo.report compact
  rw [Json.get,Json.get]
  split <;> cases r.frame <;> exact ⟨rfl,rfl⟩

def Reported (doc : Lean.Json) (name : String) (names : Array String) :=
  ∃ xs, field? doc "signatures" = some (.arr xs) ∧ ∃ r ∈ xs, field? r "name" = some (.str name) ∧
    field? r "effects" = compact names.toList

theorem query {m : Interface} (sent : field? logical m.origin = some m.api) (member : f ∈ exported m)
    (req : request = none ∨ request = some (Signatures.qualified m f.name.text))
    (ok : callableSignatures m.package logical request = .ok output) :
    Reported output (Signatures.qualified m f.name.text) (effects f) := by
  obtain ⟨_,rows,⟨_,read,loaded⟩,_,rfl,appears⟩ := Signatures.report_rows ok
  obtain ⟨r,hit,seen⟩ := loaded.member (present read sent)
  have decoded : Interface.fromApi m.api = .ok r := seen.api
  obtain ⟨mod,pkg⟩ := imported_address decoded
  obtain ⟨g,member_,vis,allow,_,agrees⟩ := public_roundtrip decoded member
  obtain ⟨_,_,_,public_⟩ := exported_iff.mp vis
  let info := Signatures.ordinary r g
  have name : info.name = Signatures.qualified m f.name.text := by
    change Signatures.qualified r g.name.text = _
    simp [Signatures.qualified,mod,agrees.name]
  have bound : info.effects = (effects f).toList := by
    change g.effects.toList.map (·.text) = _
    rw [←Array.toList_map]
    exact congrArg Array.toList agrees.effects
  have ins : info ∈ rows := (appears _).mpr
    ⟨⟨r,hit,pkg,.member member_ ⟨public_,allow⟩ rfl⟩,by rw [name]; exact req⟩
  refine ⟨rows.toArray.map SignatureInfo.report,?_,info.report,Array.mem_map.mpr ⟨info,by simpa using ins,rfl⟩,?_⟩
  · rw [Signatures.encode,Json.get]; rfl
  · rw [←name,←bound]; exact compact_fields _

/-- A queried forwarding alias exposes its original public terminal's
    effect list. An empty bound has no compact field. -/
theorem query_alias (closed : Closed s m out) (sent : field? logical out.origin = some out.api)
    (absent : m.members[n]? = none) (decl : m.forwards[n]? = some d) (label : d.name.text = n) (listed : n ∈ m.order)
    (req : request = none ∨ request = some (Signatures.qualified out n))
    (ok : callableSignatures out.package logical request = .ok output) :
    ∃ owner name target, Below s (owner,name) (m,n) ∧ Known s owner ∧ owner.members[name]? = some target ∧
      target.public ∧ Reported output (Signatures.qualified out n) (effects target) := by
  obtain ⟨f,member,eq,u,k,t,path,known,leaf,public_,copy⟩ := sent_alias closed absent decl label listed
  have request := query sent member (eq.symm ▸ req) ok
  exact ⟨u,k,t,path,known,leaf,public_,by simpa only [eq,effects,copy] using request⟩

end ViveProofs.Effects.Package.Transport
