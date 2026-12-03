-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Registry
import ViveProofs.Effects.Package.Transport.Import
import ViveProofs.Effects.Package.Transport.Rows

/-! The package API's logical JSON header transports public effect
    names, including the inherited names of a forwarding declaration. -/
namespace ViveProofs.Effects.Package.Transport
open Vive.Surface.Package

theorem imported_address {m : Interface} (read : Interface.fromApi m.api = .ok out) :
    out.name = m.name ∧ out.package = m.package := by
  obtain ⟨n,p⟩ := address m
  obtain ⟨n',p'⟩ := loaded_address read
  exact ⟨Except.ok.inj (n'.symm.trans n),Except.ok.inj (p'.symm.trans p)⟩

theorem transferred {m : Interface} (read : Interface.fromApi m.api = .ok out) (mem : f ∈ exported m) :
    ∃ g, Stored out g ∧ Agreement f g := by
  have loaded := loaded_rows read (array m)
  have in_ : tagged m f ∈ rows m := Array.mem_map.mpr ⟨f,mem,rfl⟩
  obtain ⟨g,got⟩ := loaded.parses _ in_
  exact ⟨g,(loaded.members g).mpr ⟨_,in_,got⟩,(tagged_member m f).1.imported (imported got)⟩

theorem original {m : Interface} (read : Interface.fromApi m.api = .ok out) (member : Stored out g) :
    ∃ f ∈ exported m, Agreement f g := by
  have loaded := loaded_rows read (array m)
  obtain ⟨_,hit,decode⟩ := (loaded.members g).mp member
  obtain ⟨f,mem,rfl⟩ := Array.mem_map.mp hit
  exact ⟨f,mem,(tagged_member m f).1.imported (imported decode)⟩

/-- The visible member is retrievable under its original key, with
    the same physical symbol, visibility, and ordered effect names. -/
theorem public_roundtrip {m : Interface} (read : Interface.fromApi m.api = .ok out) (mem : f ∈ exported m) :
    ∃ g, out.members[f.name.text]? = some g ∧ g ∈ exported out ∧ f.name.text ∉ out.privateFinalizers ∧
      key out g.name.text = key m f.name.text ∧ Agreement f g := by
  obtain ⟨g,⟨hit,listed,visible⟩,agrees⟩ := transferred read mem
  obtain ⟨_,_,_,pub⟩ := exported_iff.mp mem
  obtain ⟨mod,pkg⟩ := imported_address read
  refine ⟨g,?_,exported_iff.mpr ⟨_,listed,hit,by rw [agrees.public]; exact pub⟩,?_,?_,agrees⟩
  · rw [←agrees.name]; exact hit
  · rw [←agrees.name]; exact visible
  · simp [key,mod,pkg,agrees.name]

private theorem alias_name (h : Resolves s m n f) (absent : m.members[n]? = none) (decl : m.forwards[n]? = some d) :
    f.name = d.name ∧ f.public := by
  cases h with
  | member hit => cases absent.symm.trans hit
  | alias _ found _ _ made =>
    cases Option.some.inj (decl.symm.trans found)
    exact ⟨made.name,made.public⟩

theorem sent_alias (closed : Closed s src sent)
    (missing : src.members[n]? = none) (decl : src.forwards[n]? = some d) (label : d.name.text = n) (listed : n ∈ src.order) :
    ∃ f ∈ exported sent, f.name.text = n ∧ ∃ owner name terminal, Below s (owner,name) (src,n) ∧
      Known s owner ∧ owner.members[name]? = some terminal ∧ terminal.public ∧ f.effects = terminal.effects := by
  have claim : n ∈ src.forwards := by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,decl]
  obtain ⟨f,u,k,t,hit,path,known,leaf,public_,copy⟩ := closed.forwarded claim missing
  have rule := (closed.member _ _).mp hit
  obtain ⟨name,vis⟩ := alias_name rule missing decl
  have member : f ∈ exported sent := exported_iff.mpr ⟨n,by rw [closed.header]; exact listed,hit,vis⟩
  exact ⟨f,member,by rw [name,label],u,k,t,path,known,leaf,public_,copy⟩

/-- From the input request of a closed module to the reloaded
    archive member and its public leaf in the original scope. -/
theorem alias_roundtrip (closed : Closed s src sent) (pass : Interface.fromApi sent.api = .ok loaded)
    (missing : src.members[n]? = none) (decl : src.forwards[n]? = some d) (label : d.name.text = n) (listed : n ∈ src.order) :
    ∃ g owner name terminal, loaded.members[n]? = some g ∧ g ∈ exported loaded ∧ n ∉ loaded.privateFinalizers ∧
      key loaded g.name.text = key src n ∧ Below s (owner,name) (src,n) ∧ Known s owner ∧
        owner.members[name]? = some terminal ∧ terminal.public ∧ effects g = effects terminal := by
  obtain ⟨f,member,eq,u,k,t,path,known,leaf,public_,copy⟩ := sent_alias closed missing decl label listed
  obtain ⟨g,base,mem,clear,physical,agree⟩ := public_roundtrip pass member
  rw [eq] at base clear physical
  exact ⟨g,u,k,t,base,mem,clear,by rw [physical,closed.header],path,known,leaf,public_,
    by rw [agree.effects]; exact congrArg (Array.map (fun t : Vive.Surface.Token => t.text)) copy⟩

end ViveProofs.Effects.Package.Transport
