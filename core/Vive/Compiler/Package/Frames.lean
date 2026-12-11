-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Unit
import Vive.Core.SSA.Build

/-! Capture a checked frame for publication. Opening a body or a memo
    rebuilds SSA against the consumer's current signature table. -/
namespace Vive.Compiler.Package
open Core

def SavedFrame.capture (p : CheckedProc) : SavedFrame :=
  ⟨p.unwind, p.occupied, p.implicitForgets⟩

def SavedFrame.open (f : SavedFrame) (decl : Proc) (code : Array Instr) (signatures : SSA.Signatures) : CheckedProc :=
  {CheckedProc.ofCode decl code f.unwind f.occupied signatures with implicitForgets := f.forgets}

def SavedFrame.body (frame : SavedFrame) (p : CheckedProc) : Body :=
  ⟨frame, p.decl, p.code, p.excludesExplicitFault⟩

def Body.pack (p : CheckedProc) : Body := (SavedFrame.capture p).body p

def Body.open (b : Body) (signatures : SSA.Signatures) : CheckedProc :=
  {b.toSavedFrame.open b.decl b.code signatures with excludesExplicitFault := b.excludesExplicitFault}

end Vive.Compiler.Package
