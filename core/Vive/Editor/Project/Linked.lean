-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project

namespace Vive.Editor.Project

/-- Successful admission of the whole manifest, in dependency order. Keep
    each package's captured syntax with the unit used to link its bodies. -/
structure Linked where
  project : Project
  images : List (PackageInput × PackageImage)
  checked : Core.Checked

def link (p : Project) : Core.Result Linked := do
  let images ← p.packages.toList.mapM fun spec => do
    return (spec, ← p.images.get! spec.request.identity)
  return ⟨p,images,← Compiler.Package.link (images.map (·.2.unit))⟩

def Linked.documents (p : Linked) : Std.HashMap String Document :=
  p.images.foldl (fun docs (_,img) => docs.insertMany img.docs) {}

end Vive.Editor.Project
