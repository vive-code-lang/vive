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

## Typed holes

Put `??name` where you need an expression. Each name is unique in the
selected file. A bare `??` uses its one-based line and column, such as
`3:12`. A Surface value expression can contain a hole wherever the solver
can infer its type. In a logical `fn`, replace a whole `return` or `fail`
payload, an assignment to a known place, a typed initializer, or the expression after the
header's `=`. A hole can also stand for a whole frame statement.

For example, save this draft as `route.vive`.

```vive
fn route(take x:owner, flag:word) -> y:owner ! x
  if flag
    fail ??keep
  else
    return ??send
```

```sh
./dev holes route.vive
./dev holes route.vive --fill send 'move x'
./dev holes route.vive --fill send 'move x' --fill keep x
```

On refusal, `x` must stay live. On success, the owner must leave `x`
and enter `y`. The first query suggests `x` and `move x` on the respective
branches. The second checks the proposed move and still reports `keep`.
Only the third reports `"admitted": true`. All three leave the file untouched.

For a package, append `--project DIR` and any `--feature NAME` arguments.
In LSP, send `vive/holes` with a versioned `textDocument` and an optional
`fills` object mapping names to replacement text. The query reads the
current open buffers. The response contains the proposed LSP `edits` and
remaining `holes`. Ranges refer to the original buffer in UTF-16 units.
Ordinary completion at a hole returns suggestions that replace the marker.

Each hole reports its expected type and any loan roots, live owners, held
grants and requirements. Under `slots`, `typePermissions` and
`requiredLive.ok` / `requiredLive.err` have the same meaning as in
[call inspection](../../core/design/checked-declarations.md#inspect-a-call).
The `places` map resolves shadowed frame names to their slots.
Surface values also list visible lexical bindings and known numeric
bounds. A suggested call shows its argument or slot bindings and effects.

Suggestions are local. The editor tries values, moves, field loans and
single calls with arguments chosen by name, origin or unambiguous type.
It skips unfinished callees, their callers and calls that need protocol
grants. It doesn't search all argument combinations. You can supply other
expressions with `--fill`.

Each query checks the proposed edits together. For remaining holes it
suspends the unfinished frame paths and infers value types with private
placeholders. A suspended path has no continuation until it is filled.
Local success can't establish what a filled branch will do to a later
join or caller. An incomplete result always has `"admitted": false`.
A rejected proposal returns the compiler diagnostic. Only a complete
overlay goes through ordinary admission without placeholders. No query
runs the program, and builds reject source with unresolved holes.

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
