-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.IndexedSort

open ViveProofs.Libraries.IndexedSort

run_cmd
  let path ← IO.FS.realPath "../../core/tests/integration/object_views/access.vive"
  let text ← IO.FS.readFile path
  let wordClient := text ++ "\nfn order_words(edit child:mutview<word>)\n  view_sort_unstable(edit child)?\n"
  let files ← Vive.Source.load path [(path.toString,wordClient)]
  let _ ← IO.ofExcept (certifyWords files "order_words")
  let indexed ← IO.FS.realPath "../../core/std/indexed_sort.vive"
  let algorithm ← IO.FS.readFile indexed
  let altered := algorithm.replace "if order == 0\n      best = other" "if order == 2\n      best = other"
  let broken ← Vive.Source.load path [(path.toString,wordClient),(indexed.toString,altered)]
  let _ ← IO.ofExcept (Vive.Compiler.fromFiles broken)
  if (certifyWords broken "order_words").isOk then
    throwError "certified heap descent that chooses the smaller child"
  IO.println "indexed sort: verified all word inputs and rejected reversed heap choice"
