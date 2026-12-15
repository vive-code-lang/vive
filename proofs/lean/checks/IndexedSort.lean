-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Libraries.IndexedSort

open ViveProofs.Libraries.IndexedSort

run_cmd
  let path ← IO.FS.realPath "../../core/tests/integration/object_views/access.vive"
  let text ← IO.FS.readFile path
  let records ← Vive.Source.load path
  let event ← IO.ofExcept (certify records "order_rows" .opened)
  let u32 := Keys.Key.integer ⟨false,.u32⟩
  if event.key ≠ .member 0 u32 (.member 1 u32 .unit) then
    throwError "expected ordering by page followed by line"
  let extra := "
record TimedKey repr C order time:i16 flags:u32 derive copy forget
record TimedEnvelope repr C ignored:f32 order header:TimedKey order score:u8 derive copy forget
pub fn order_nested(rows:mutview<TimedEnvelope>)
  view_sort_unstable(rows)?
"
  let nested ← Vive.Source.load path [(path.toString,text ++ extra)]
  let env ← IO.ofExcept (certify nested "order_nested")
  let time := Keys.Key.member 0 (.integer ⟨true,.u16⟩) .unit
  if env.key ≠ .member 1 time (.member 2 (.integer ⟨false,.u8⟩) .unit) then
    throwError "expected ordering by signed nested time followed by unsigned score"
  let wordClient := text ++ "\npub fn order_words(child:mutview<word>)\n  view_sort_unstable(child)?\n"
  let files ← Vive.Source.load path [(path.toString,wordClient)]
  let _ ← IO.ofExcept (certifyWords files "order_words")
  for (file,before,after) in [
      ("indexed_heap.vive","if order == 0","if order == 2"),
      ("view_sort.vive","if moved > limit","if moved >= limit")] do
    let library ← IO.FS.realPath ("../../core/std/" ++ file)
    let algorithm ← IO.FS.readFile library
    let altered := algorithm.replace before after
    if altered == algorithm then throwError "missing ordering test in {file}"
    let broken ← Vive.Source.load path [(path.toString,wordClient),(library.toString,altered)]
    let _ ← IO.ofExcept (Vive.Compiler.fromFiles broken)
    if (certifyWords broken "order_words").isOk then throwError "certified changed ordering test in {file}"
  IO.println "indexed sort: verified word, projected and nested record orders and rejected changed heap and insertion tests"
