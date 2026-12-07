-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Fields
import ViveProofs.CoreSyntax.Ebnf.Nominal.Derive
import ViveProofs.CoreSyntax.Ebnf.Nominal.Origin
import ViveProofs.CoreSyntax.Ebnf.Nominal.Layout
import ViveProofs.CoreSyntax.Ebnf.Nominal.Arms

/-! The complete lexical product combines its optional origin,
    fields and derivation suffix. Variants reuse both outer clauses. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Grammar.Rule (ref)
open Vive.Source (RecordMembers)
open Physical.Nominal (Members Attributes Fields originWords Cases NameForm)

def contents (m : RecordMembers) :=
  originWords m.anchor m.viaField m.paired ++ (m.fields ++ (m.derives ++ ["\n"]))

theorem parts (h : Members words m) : words ++ ["\n"] = layout m ++ contents m := by
  rw [h.words]
  simp [contents,layout,List.append_assoc]

namespace Rules

theorem items (r : Rules g) (a : Attributes scope raw m attrs_) (f : Fields scope raw m.productFields [] fs rs) :
    Written g (ref "storage-product") (contents m) :=
  ((r.origin a).seq ((r.members f).seq (r.ending a.derives))).grant (r.forms _ product (by simp [shapes]))

theorem ordinary (r : Rules g) (h : NameForm name_ n ps) (cut : Members words m) (a : Attributes scope raw m attrs_)
    (f : Fields scope raw m.productFields [] fs rs) (ok : Symbols m.allocator) (drop : Disposer m.disposer) : Written g body (name_ :: (words ++ ["\n"])) := by
  rw [parts cut]
  exact (declared h).seq ((r.attributes cut a ok drop).seq (r.items a f))

theorem tagged (r : Rules g) (h : NameForm name_ n ps) (cut : Members words m) (a : Attributes scope raw m attrs_)
    (flag : raw.isVariant) (cs : Cases scope raw m.fields as) : Written g options (name_ :: (words ++ ["\n"])) := by
  rw [parts cut,noLayout a (.inr (.inr flag))]
  exact (declared h).seq ((r.origin a).seq (r.choice cs (r.ending a.derives)))

theorem borrowed (r : Rules g) (h : NameForm name_ n []) (cut : Members words m) (a : Attributes scope raw m attrs_)
    (flag : raw.isHostView) (f : Fields scope raw m.productFields [] fs rs) :
    Written g (ref "storage-host") ("host" :: name_ :: (words ++ ["\n"])) := by
  rw [parts cut,noLayout a (.inl flag)]
  exact ((Written.lit "host").seq ((concrete h).seq (r.items a f))).grant (r.forms _ host (by simp [shapes]))

theorem owned (r : Rules g) (h : NameForm name_ n []) :
    Written g (ref "storage-opaque") ["opaque",name_,"\n"] :=
  ((Written.lit "opaque").seq ((concrete h).seq Written.nl)).grant (r.forms _ owner (by simp [shapes]))

end Rules
end ViveProofs.CoreSyntax.Ebnf.Nominal
