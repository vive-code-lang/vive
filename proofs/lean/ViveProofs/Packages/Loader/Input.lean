-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Loader.Product

/-! A successful package load binds the filesystem snapshot selected by
    the manifest, provider choices and text overlay. -/
namespace ViveProofs.Packages.Loader
open Vive.Compiler.Package
open Vive.Surface.Package (Inputs inputFiles)
open ViveProofs.Diagnostics.Editor (Returned)
open _root_.System (FilePath)

abbrev Overlay := Std.HashMap String String
abbrev Units := List Vive.Compiler.Package.Unit

def input (r : SourceRequest) (root : FilePath) (choices : Vive.Source.Implementations) :=
  inputFiles root choices r.identity r.sources (r.logicalModules.getD [])
    (r.logicalImports.getD []) (r.dependencyNames.getD [])

def capture (inputs : Inputs) (choices : Vive.Source.Implementations) (overlay : Option Overlay) :=
  Vive.Source.captureRoots inputs.roots.toList (overlay.getD {}).toList choices
    (modules := inputs.modules) (owners := inputs.owners)
    (interfaces := Std.HashSet.ofList inputs.interfaces.values)

structure Capture (r : SourceRequest) (deps : Units) (overlay : Option Overlay) (retain : Bool)
    (u : IO.RealWorld) (loaded : LoadedSources) where
  root : FilePath
  choices : Vive.Source.Implementations
  inputs : Inputs
  snapshot : Vive.Source.Files
  resolved : IO.RealWorld
  configured : IO.RealWorld
  start : IO.RealWorld
  stop : IO.RealWorld
  directory : Returned (IO.FS.realPath r.directory) u root resolved
  selection : Returned (r.resolveProviders (root.toString ++ "/")) resolved choices configured
  manifest : Returned (input r root choices) configured inputs start
  acquired : Returned (capture inputs choices overlay) start snapshot stop
  bound : bindSources r deps inputs snapshot overlay.isSome retain = .ok loaded

theorem acquired (read : Returned (loadSources r deps overlay retain) u loaded v) :
    Nonempty (Capture r deps overlay retain u loaded) := by
  unfold loadSources at read
  obtain ⟨root,mid,loc,read⟩ := Returned.then_.mp read
  obtain ⟨choices,configured,selection,read⟩ := Returned.then_.mp read
  obtain ⟨inputs,start,manifest,read⟩ := Returned.then_.mp read
  obtain ⟨snapshot,stop,sources,read⟩ := Returned.then_.mp read
  obtain ⟨_,_,_,read⟩ := Returned.then_.mp read
  exact ⟨⟨root,choices,inputs,snapshot,mid,configured,start,stop,loc,selection,manifest,sources,
    (Returned.lifted.mp read).1⟩⟩

end ViveProofs.Packages.Loader
