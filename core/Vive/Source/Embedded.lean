-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Binding

namespace Vive.Source

/-- Bind an embedded set of sibling files using the same import rows and
    lexical scopes as the file loader. Snapshots keep edges in reverse order. -/
def Files.embedded (texts : Texts) : Except String Files :=
  let dependencies := Std.HashMap.ofList <| texts.map fun (file,src) =>
    let dir := (System.FilePath.mk file).parent
    let imports := (fileImports src none).toList.reverse.map fun dep =>
      dir.elim dep.name fun parent => (parent / dep.name).toString
    (file,imports)
  ({texts,dependencies} : Files).bindFrameImports

end Vive.Source
