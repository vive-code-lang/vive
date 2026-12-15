-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Binding

namespace Vive.Source

/-- Bind an embedded root followed by its dependencies using the same import rows and
    lexical scopes as the file loader. Snapshots keep edges in reverse order. -/
def Files.embedded (texts : Texts) : Except String Files := do
  let mut files : Files := {sourceTexts := texts, localImports := false}
  for (file,raw) in texts do
    let src ← Comments.read file raw
    let header ← ImportHeader.read file src
    let dir := (System.FilePath.mk file).parent
    let deps := header.items.toList.reverse.map fun dep =>
      dir.elim dep.label fun parent => (parent / dep.label).toString
    files := {files with
      texts := (file,src) :: files.texts,
      preambles := files.preambles.insert file header,
      dependencies := files.dependencies.insert file deps}
  ({files with texts := files.texts.reverse} : Files).bindFrameImports

end Vive.Source
