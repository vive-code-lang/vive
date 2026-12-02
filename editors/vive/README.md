# Vive editor support

The standalone grammar in `syntaxes/vive.tmLanguage.json` highlights `.vive`
files in TextMate-compatible editors and renderers. Its scope is `source.vive`.
It recognizes Core procedure signatures, instructions, labels, capabilities
and byte literals, Surface modules and expressions, and the numeric
prototype's `fn` declarations. The grammar supplies token scopes; the editor theme supplies colors. Highlighting does not check or compile Vive source.

## Language server

Build the server from the checkout, then point a language client at the resulting
executable. It speaks LSP over standard input and output.

```sh
cd core
lake build viveLsp
cd ..
./vive lsp
```

For a mixed package, use `./vive lsp --project DIR`. This resolves the
`vive.toml` graph with the project's Python 3.11+ manifest reader and checks
in-memory edits with the package compiler. Add `--feature NAME` for each
selected feature. Reload the server after changing manifests or replacing a
package archive. Source dependencies support navigation to implementations.
An object-only dependency can supply signatures without navigable source.

For a standalone Surface file, use `--core-library FILE` to supply a provider.
The server checks open
buffers in memory. An unsaved import shadows its file on disk and updates
dependent diagnostics. Closing the buffer restores the disk version.

- **Go to definition and hover** resolve visible imported members, procedure
  signatures and places. Surface variable uses follow the type checker's
  binding origins, including shadowing. Physical frames use checked slot
  names and declaration sites.
- **Completion and signature help** use the same signatures as the command
  line. During an incomplete edit, suggestions can include the last successful
  snapshot. **Document symbols** list the current file's declarations.
- **Find references** searches open documents. Diagnostics report the first
  error returned by the compiler for each checked root.

For [Core state and call trials](../../core/design/checked-declarations.md#inspect-a-call),
send `vive/inspect` with the open `textDocument` (`uri` and `version`),
`entry` and either an LSP `position` or a zero-based Core `pc`. A position
selects the whole source line. Optional `trials` is an array of replacement
lines. Each trial gets the same unsaved buffers. Project sessions also
recheck affected packages. The query leaves the editor state unchanged.

A client can send `vive/checkBodyEdit` with `textDocument` containing the open
file's `uri` and `version`, an `entry` name and replacement `text` including both
braces. The server parses one complete Surface body and checks the proposed
source in the current overlay. It returns a versioned LSP workspace edit on
success. No file or buffer changes until the client applies that edit. The
[command-line body editor](../../surface/EDITING.md) handles on-disk revisions.

The server uses the Lean module and frame frontends. It does not check the
independent numeric prototype. Run `make test-core-tooling` from the repository
root for a protocol session and the [native debugger fixtures](../../core/design/debugging.md).
The latter require Clang and either LLDB or GDB with GNU addr2line.

## VS Code

Install the extension with `code --install-extension vive-syntax.vsix` or
**Extensions → Install from VSIX**. For language features in a trusted workspace,
set `vive.languageServer.path` in User Settings to the absolute path of
`core/.lake/build/bin/viveLsp`. Use `vive.languageServer.arguments` for optional
arguments and reload the window. Leaving the path empty enables highlighting
alone.

Try it directly from the repository root.

```sh
(cd editors/vive && npm ci)
code --extensionDevelopmentPath="$PWD/editors/vive" core/examples/read-span.vive
```

To package the client and its runtime dependencies with Node.js 22 and npm,
run the following from the repository root.

```sh
stage=$(mktemp -d)
cp -R editors/vive/syntaxes editors/vive/extension.cjs editors/vive/package*.json editors/vive/README.md LICENSE NOTICE "$stage/"
(cd "$stage" && npm ci --omit=dev && npx --yes --package=@vscode/vsce@3.9.2 vsce package --out vive-syntax.vsix)
code --install-extension "$stage/vive-syntax.vsix"
```

## Other consumers

Associate the extension `.vive` with the grammar in your host's TextMate
registry. For example, with Shiki installed, run this ES module from the
repository root:

```js
import { readFile } from "node:fs/promises";
import { createHighlighter } from "shiki";

const grammar = JSON.parse(await readFile("editors/vive/syntaxes/vive.tmLanguage.json", "utf8"));
const highlighter = await createHighlighter({ langs: [grammar], themes: ["github-dark"] });
const source = await readFile("core/examples/read-span.vive", "utf8");
const html = highlighter.codeToHtml(source, { lang: "vive", theme: "github-dark" });
highlighter.dispose();
```

## Grammar tests

From `editors/vive`, run `npm ci` and `npm test`. The tests tokenize source
with VS Code's TextMate engine and Oniguruma.
