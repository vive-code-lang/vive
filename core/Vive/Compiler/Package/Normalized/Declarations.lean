-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Source.Syntax

/-! Source and Core instruction lines retain their stored words in an archive. -/
namespace Vive.Compiler.Package.Normalized

def line (ln : Source.Line) : Source.Line := {ln with content := .text ln.words}

def declaration (d : Source.Declaration) : Source.Declaration :=
  {d with header := line d.header, body := d.body.map line}

def header (m : Source.Module) : Source.Module := {m with declarations := m.declarations.map declaration}

def text (ln : Core.Line) : Core.Line := {ln with content := .text ln.words}

def procedure (p : Core.Proc) : Core.Proc := {p with body := p.body.map text}

def slice (s : Core.SliceInterface) : Core.SliceInterface := {s with source := procedure s.source}

end Vive.Compiler.Package.Normalized
