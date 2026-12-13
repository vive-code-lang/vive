-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput
import Vive.Source.Module
import ViveProofs.Libraries.Authored.Client.Certificate

/-! One JSON line per captured authored library. A directory
    input includes its top-level modules and native variants. -/
open ViveProofs.Libraries.Authored
open System (FilePath)

private def list (dir : FilePath) : IO (List FilePath) := do
  let xs ← dir.readDir
  return xs.toList.filterMap fun f => if f.path.extension == some "vive" then some f.path else none

private def modules (path : FilePath) : IO (List FilePath) := do
  if !(←path.isDir) then return [path]
  let root ← list path
  let native := path/"native"
  if ←native.isDir then return root++(←list native)
  return root

private def report (path : FilePath) : IO String := do
  let files ← Vive.Source.load path
  let i ← IO.ofExcept (discover files)
  return (reportModule i).compress

def main (args : List String) : IO UInt32 := do
  if let "--client" :: rest := args then
    let [path,root] := rest | throw (.userError "expected --client FILE ROOT")
    let files ← Vive.Source.load path
    let lib ← IO.ofExcept (discover files)
    IO.println (← IO.ofExcept (Client.report lib root)).compress
    return 0
  let paths := if args.isEmpty then ["../../core/std"] else args
  let files := (←paths.mapM fun path => modules (System.FilePath.mk path)).flatten
  let files := files.mergeSort (fun p q => p.toString ≤ q.toString)
  let jobs ← files.mapM fun path => IO.asTask (report path)
  let mut code : UInt32 := 0
  for (path,job) in files.zip jobs do
    match job.get with
    | .ok line => IO.println line
    | .error why =>
      let v := Vive.JsonOutput.object [("path",.string path.toString),("error",.string why.toString)]
      IO.println v.compress
      code := 1
  return code
