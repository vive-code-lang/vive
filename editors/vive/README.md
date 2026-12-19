# Vive editor support

The VS Code extension highlights `.vive` files with a [TextMate grammar](syntaxes/vive.tmLanguage.json) for Surface, Core and the numeric prototype. Connect the language server to navigate between definitions, see compiler diagnostics as you type and try replacements for unfinished expressions in Surface and Core.

## VS Code

Try highlighting from a checkout with VS Code 1.82 or later and the `code` command. Leave `vive.languageServer.path` empty. Run the shell commands in this guide from the repository root.

```sh
code --extensionDevelopmentPath="$PWD/editors/vive" core/tests/integration/tooling/middle.vive
```

The development window should highlight `middle.vive`. To enable navigation in a trusted workspace, install the checkout's language client with Node.js and npm.

```sh
npm ci --prefix editors/vive
```

For the server, [install the compiler wheel](../../python/README.md#install-the-compiler). With its Python environment active, run `command -v vive`. In VS Code User Settings, set `vive.languageServer.path` to that absolute path and `vive.languageServer.arguments` to `["lsp"]`.

To use a checkout build, install Python 3.11+ and the [Core toolchain](../../core/README.md#try-it). Build the server, set `vive.languageServer.path` to the printed path and leave the arguments empty.

```sh
./dev build viveLsp
printf '%s\n' "$PWD/core/.lake/build/bin/viveLsp"
```

Run **Developer: Reload Window**. In [middle.vive](../../core/tests/integration/tooling/middle.vive), use **Go to Definition** on `increment` in `a.increment(x)`. It should open the declaration in [arithmetic.vive](../../core/tests/integration/tooling/arithmetic.vive). If you see highlighting alone, check the server settings, workspace trust and that the file is open from disk.

### Install the extension

For regular use, build a VSIX with Node.js 22 or later and npm. The package includes the grammar and VS Code client. Keep the compiler in its Python environment or checkout so it can locate the package resolver.

```sh
stage=$(mktemp -d)
cp -R editors/vive/syntaxes editors/vive/extension.cjs editors/vive/package*.json editors/vive/README.md LICENSE NOTICE "$stage/"
(
  cd "$stage" &&
  npm ci --omit=dev &&
  npx --yes --package=@vscode/vsce@3.9.2 vsce package --no-gitHubIssueLinking \
    --baseContentUrl https://github.com/vive-code-lang/vive/blob/main/editors/vive \
    --out vive-syntax.vsix
)
code --install-extension "$stage/vive-syntax.vsix"
```

You can also select the resulting file in **Extensions → Install from VSIX**. Once installed, remove the temporary stage and configure the server as above.

## Language server

Choose the source context before starting a session. In VS Code, set `vive.languageServer.arguments` in User Settings and reload the window. Replace the example paths with absolute paths.

| Source context | Installed `vive` | Built `viveLsp` |
| --- | --- | --- |
| Standalone file and its imports | `["lsp"]` | `[]` |
| Standalone file with an explicit Core provider | `["lsp", "--core-library", "/path/to/provider.vive"]` | `["--core-library", "/path/to/provider.vive"]` |
| Package with a `vive.toml` manifest | `["lsp", "--project", "/path/to/project"]` | `["--project", "/path/to/project"]` |

Append `"--feature", "NAME"` for each enabled package feature. A project session invokes the build's Python manifest resolver at startup. Reload after editing a manifest or replacing an archive. You can navigate to functions in source dependencies even when a packed caller includes their signatures. Object-only dependencies supply signatures.

When expanding a template exposes an error in a source dependency, the server marks the token in that file. For a packed dependency, it reports the error in the open document and includes the original source address.

**Other LSP clients** can run `vive lsp` from the wheel or `./vive lsp` from a checkout over standard input and output. For a mixed-language example, launch `vive lsp --project core/tests/integration/packages/mixed` from the repository root. In [client.vive](../../core/tests/integration/packages/mixed/client.vive), follow `packet.valid` to the Surface body in [policy.vive](../../core/tests/integration/packages/mixed/policy.vive), then follow `read` to the Core body in [reader.vive](../../core/tests/integration/packages/mixed/reader.vive).

The server checks open buffers together, including the selected Core provider and its imports. A package module can import a new sibling file before you save it. Renaming a declaration in an unsaved buffer updates its callers' diagnostics. Closing the buffer restores the disk version for the next check. Inspection checks each proposed line against the captured provider and its imports.

| Editor action | What the server uses |
| --- | --- |
| Definition and hover | Visible imported members, signatures and places. In a [mixed module](../../core/tests/integration/typed_modules/mixed.vive), `round` keeps its `Temp` input and result. Imported functions show their checked types and requirements such as `!{spawn}` and link to the original declaration. Frame signatures and fields show the shortest visible type alias. Each alias links to the same declaration. If a record selects `left(score):Item`, both `row.score` and `row.left.score` lead to the stored field. For a cell containing that record, `box.score` and `box[0].score` do too. Completion lists only readable fields. Inside a branch, `n := n + 1` reads the enclosing `n`. The next use in that branch selects the new binding. After the branch, `n` again selects the enclosing binding. In `fn value(value:word)`, `value(value)`, `invoke value value out ?` and `call value value out ?`, the first name selects the procedure and the second selects the slot. |
| Completion and signature help | Signatures show the visible type names, input modes and defaults, including `&T` for a loan and `T[N]` for a fixed array. A forwarded group highlights the first parameter it supplies. A label such as `right.y:` highlights that member. `invoke`, `if try` and a call that labels a vacant destination show the full frame, including both exits. During an incomplete edit the server can draw on the last successful check. |
| Document symbols and references | Declarations in the selected file for symbols, uses across open documents for references. Select a name in a `module` header to find imports and uses under each local qualifier. A package qualifier links to the module header in its interface or, if none is declared, the first Surface file in the manifest. This includes modules containing only frame procedures. |
| Diagnostics and quick fixes | The first compiler error for each checked root, reported at its source location. A missing argument mode shows the callee's parameter using the caller's visible type names and suggests the required spelling. Use [Quick Fix](#requests-for-editor-clients) to try a checked edit. |

Hover and completion show the source spelling of a hyphenated type, even
inside a type argument such as ``Box<`Lane-2`>``. Quote each hyphenated
component of an imported name, as in `` `rate-book`.`Lane-2` ``.

In [the scoped task example](../../surface/spec/examples/tasks.vive), **Go to Definition** on `first` in `await first` selects the spawn binding. Hover explains when to await that child.

In `import std.words as w`, select `std`, `words` or `w` to open the module. The link selects the declared header even if a catalog member is named `module`. Quoted paths can include spaces and braces, as in `import "helpers {1}.vive" as h`. **Find All References** lists each imported path once, along with its qualifiers.

For [standard modules](../../core/std/modules.md), use the standalone file settings. In `import std.utf8 (utf8_validate as validate)`, either name leads to the declaration in the installed module. **Find All References** on `validate` or `utf8.utf8_validate` includes both names in the import and calls under either spelling in open files.

In a `match try` arm such as `ok(value) => return value`, hover shows the type of that successful output. **Go to Definition** on the second `value` selects the pattern. In `next(value:value)` or `invoke next value:value out:out ?`, the first `value` selects the parameter in `next`. The second selects the local argument. After the arm, an outer binding named `value` is visible again. In namespaces and `static for` bodies, these links use the original branch and declaration positions.

Two files can each declare a private procedure named `read`. Place and type references inside each body follow that file’s declarations. If a record and a procedure share the name `Item`, the annotation in `value:Item` selects the record. The call in `Item(value.x)` selects the procedure. The outline lists both declarations.

After `next := fn:Step`, calls to `next` in the same branch link to that local worker. Its initializer and calls after the branch still see the enclosing name. A label such as `amount` in `next(amount:3)` links to `Step` in the worker header. Signature help shows the declared parameters and leaves out captured variables. Open the source to navigate the body. A packed procedure header omits the table of local bindings.

When a fragment emits a local worker, **Go to Definition** follows the
binding selected by the compiler, including through a nested worker. Try
this in one file or open the fragment and caller in the same project.

```vive
fragment Make(place item, syntax name, syntax arg=item)
  name := fn({arg}:word):word => item
pub fn main():word
  saved := 5
  expand Make(saved, first)
  expand Make(saved, second, item)
  return first(item:13) +% second(item:17)
```

Both calls open `name` in the fragment. Both labels open `{arg}`.
In `first`, the default gives the worker's input its name in the
fragment's scope. The body reads that input and returns 13. In `second`,
the caller supplies the name, and the body reads the captured `item`
and returns 5. **Find All References** on the first call's label includes
the body read. On the second call's label it finds just that call.
The [project example](../../core/tests/integration/tooling/project_lsp.py)
also follows a local from a nested worker back to its declaration.

Suppose the caller supplies `item` for `syntax key` in `fn({key}:Row)`.
In `{key}.n +% item.n`, `{key}` leads to the worker input and
`item` leads to the fragment’s captured `place item`. Each `n` leads
to the field of its own record. A call label written `{key}:` also
leads to the worker input. If the header opens the field with
`fn({key}(n):Row)`, bare `n` leads to the opening. If nested workers
both open `v3`, a generated `v{K}` with `K=3` appears only in the
nearest opening’s references.

For a qualified input such as `fn(..{key}:Step)`, both parts of
`{key}.n` lead to `{key}` in the header. If the caller supplies
`item` as the name, `item.n` still leads to the captured place
and its record field.

Suppose a fragment declares `place src, syntax item=item, syntax key=item`.
The outer worker takes `fn({item}:word)` and the inner one takes
`fn({key}:word)`. With both defaults, each worker declares `item`.
In the inner body, `item` and `{item}` lead to the inner input.
If you supply `item` for `item` and `other` for `key`, both reads
lead to the outer input. `src.n` always opens the captured record's field.

When a worker input and a capture share a label, hover over the worker
or open signature help to see which one lends each view. For a paired
position such as `Pair@item&item`, the note gives the two roles in order.

In a project file with `import west (value)` and `import east as d`, `d.value` leads to the definition in `east`. The short name `value` leads to the caller’s own manifest module if it declares that name, otherwise to `west`. If a record parameter is also named `d`, the first `d.value` in `d.value(d.value)` selects the imported procedure. The argument selects the parameter’s field. With a packed dependency, hovering over the qualifier shows the module name. There is no source location for the module.

In the [B-tree library](../../core/std/btree.vive), use **Go to Definition** on `len` inside `read_len`. Both are in `namespace btree`. Top-level signatures between namespace blocks sit outside both blocks. A member named `namespace` inside `codes` opens no namespace. The outline shows `btree_len` and selects `len` in the source. **Find All References** follows short and full names across open files, including [names selected by `calls`](../../surface/SYNTAX.md#select-calls-from-a-procedure-family). For procedures and nominal types generated by `static for`, a definition selects the template name, while references distinguish each expansion. In [std.map](../../core/std/map.vive), `Keys` and `Values` both link to `HashMap{Mode}`.

A family can bind `Space` to `red` or `blue` and `Target` to `lookup`. Inside `namespace Space`, `Target(x:n)` then calls the `lookup` declared in that namespace. A literal `fetch(x:n)` can still call the defining file’s `fetch`. **Find All References** follows each instance’s selected procedure for both the call and its `x` label.

To combine a fixed signature with one chosen by a caller, give the family parameter its own name. In `fn inc(..Gain, ..Extra)`, selecting `Gain` opens its declaration. Both `Extra` and `` `Extra` `` open the signature supplied at `instantiate`. This signature can come from an imported family. Quoting an ordinary parameter keeps its binding when it selects a procedure, type or catalog too.

For `record Page{j} value{j}:word last:word`, Go to Definition on `row.value1` selects `value{j}`. References to `Page1` or `row.last` include the matching template uses in open files. They distinguish `Page1` from `Page2` and two modules that instantiate the same family as `Page1`. Named packed layouts follow the same rules. In a generated frame, follow a field in `state` or `expose` to its declaration.

If `alpha_word` is a generic procedure, `word(x)` inside `namespace alpha` still performs a numeric conversion. References to the procedure include `word<word>(x)` and `alpha_word(x)`. Completing the procedure inserts its full name. For a value operation such as `min(x, y)`, completing a same-named procedure inserts `` `min` ``. You can also use `invoke min` to select the procedure.

For `T:float`, Go to Definition on `T` in `T.from_bits(bits)` selects the type parameter. If `T` also names an import, `` T.`from_bits` `` selects the imported procedure. In a procedure body, the numeric bound `word.max` and the encoding `x.bits` have no procedure link. Bare type annotations such as `value:word` keep their built-in meaning even with an import named `word`. For [qualified operations](../../surface/SYNTAX.md#pass-positional-values), completion quotes the selector as in `` lane.`add` ``. The layout query `sizeof<word>()` has no procedure link. Completing the procedure inserts `` `sizeof` ``.

If a type, code family and local array share the name `Key`, the three uses in `sizeof<Key[Key::*.len]>() +% Key.len` link to the type, the `codes` declaration and the array in that order. In `Key::Blue` and `Key::[Red,Blue]`, select `Blue` to open that member’s source. **Find All References** keeps those uses separate, including through an import such as `import palette (Color as Key)`. When a local record and an import both use `p`, `p.Key::*.len` selects the catalog and `p.Key.len` selects the record field.

Select `cost` in `Book::Start.cost` or `Book::cost[i]` to open the column in the schema. In `Book::cost`, it opens the member. In `p.Prices::cost[i]` and `p.Numbers[i]`, the table names link to their declarations. **Find All References** keeps these uses separate from local places, including when a template generates the table or field name. The built-in `.mask` has no declaration. Quote the name to select a column called `mask`.

For `codes Color{j} = Red Green{j}`, selecting `Green1` in `Color1::Green1` opens `Green{j}`. If a family binds `Shade` to `Green1`, both `Color1::{Shade}` and `Color1::[Shade]` refer to `Green1`. `Color1::Shade` looks for a member literally named `Shade`.

In `fn read(Rank:word):Rank => Rank(Rank)`, the result type and conversion link to the domain. The argument links to the parameter, whose scope ends with `read`. In `sizeof<array<Rank,1+2>>()` and `type.size(n,Rank[1+2])`, `Rank` links to the domain. The same holds in a local type that continues across lines. In the type `array<array<prefix,2>,prefix>`, only the first `prefix` names the element type. The initialized prefix marker and the instruction `prefix.take` stay out of its references. An instruction body introduced by `= core` or `= core(out)` keeps its places in scope through `end`, even on unindented lines. In `let r:Rank` and `locals r:Rank`, `Rank` selects the domain. In a following record, `value:Rank` again links to the domain. For `pub domain Rank = 0..9`, hover shows the inclusive limits `0 ..= 8`. In `fn id<T:integer>(T:T):T => T`, **Find All References** separates the type parameter from the place named `T`.

In [KeyValue](../../core/std/key_value.vive), **Go to Definition** on `K` in `key:K` selects `K` in `KeyValue<K,V>`. References to a type parameter stay within its record, variant or type alias.

In [`%Resource.pending`](../../core/spec/examples/structural-frame.vive), `Resource` links to the frame and `pending` to its state. In the state declaration, `tag` links to the field. In `acquire`, it links to the first `%Resource` in that procedure’s header. Hover on an imported frame lists its exposed places. After `%Resource.`, completion includes the built-in `empty` state. Archived frames provide suggestions without source links.

If you import `box as q` and `q.Row` has a field of type `leaf.Row`, hover shows `leaf.Row` even when only `box` imports `leaf`. You can follow that field to its definition. Import `leaf` in the current file to use its type name in an annotation or see it in completion. For a packed dependency, hover and completion still show its readable fields. Definition links require the source package.

In a procedure, type `input.` on a `bytes` parameter for `len` and `stride`. Given `` import boxes (`my-box` as Box) ``, follow `Box` to `` pub record `my-box`<T> data:T `` in the provider. For a `box:&Box<buffer<u8>>` parameter, typing `box.data.` offers `len` and `capacity`. Hover shows `data: buffer<u8>`. If `data` holds a record, you can follow its fields to their declarations. In `record Row count:word word:word`, `row.word` links to the second field. A variant offers `tag` when its cases are visible.

A mutable child offers `len`. In `fn choose(edit left right:mutslice<word>) -> count:word => right.len`, **Go to Definition** on `right` selects the second child. Hover shows `right: mutslice<word>` in a standalone file or a package.

After `import std.byte_layouts (LE32)`, type `raw.LE` on a byte view to complete `raw.LE32`. Hover shows the byte order and stride. **Go to Definition** selects the [template that declares the layout](../../core/std/byte_layouts.vive).

A cut of a grouped input preserves its layout. For example,
**Go to Definition** on `samples` in `row.wire[1..].samples[0]`
opens the declared field of the packet carried by `row.wire`.

Fixed layouts and storage properties have no source declaration. In
`write raw[0] u16le(u16le)`, the first `u16le` specifies the byte order
and width. **Find References** on a word parameter called `u16le`
includes the value inside the parentheses and skips the format.

After `bytefields Header 2 tag:u16le@0`, **Go to Definition** on
either part of `Header.tag` in `bytes.write raw Header.tag tag ?`
selects the layout or its field. The last `tag` names the value to
write. A local record named `Header` keeps its own fields and
references even when they have the same names.
In `Header.row.extent`, navigation follows each field of a visible
record path. If the path names an imported byte layout, select `row`
to find its declaration. The layout's `extent` is built in.

In `data.u16le.LE32[0]`, **Go to Definition** on `LE32` follows
the layout alias. The built-in `u16le` has no declaration. Completion
after `data.u16le.` or `raw.Packet.samples.bytes.` offers visible
layouts when `samples` is a packed sequence. At `raw.Packet.`, completion
includes `len`, `stride`, available layouts and the packet's fields.
A declared field takes precedence over a layout with the same name.
If the same name `data` refers to an import and a byte view,
`data.BE[0]` can select the visible layout `BE`. The call
`data.BE(2)` selects the imported procedure.

For a [named packed layout](../../surface/SYNTAX.md#read-or-edit-packed-fields-in-place), type `data.` on a `bytes<Packet>` view or `raw.Packet.` on raw bytes to see the fields. The same suggestions follow a cut such as `data[..4].` or a call such as `borrow(data).` with a single declared result. Keep the receiver on the same line as the dot. Hover shows the scalar type, format and byte offset for each access. Go to Definition selects the field in its layout. In a file or package, `type View = bytes<Packet>` also exposes those fields under `raw.View.`. If you import `View as ColumnView`, `raw.ColumnView` links to `View` and each field links to `Packet`.

Use **Go to Definition** on `chosen` after `place chosen = src.Cell`, on an opened name such as `Cell` in `fn read(src.Cell:bytes)`, or on `item` inside `for place item in chosen`. The link selects the local declaration. For names introduced by `src(..)` it selects `..`. For names supplied by `..Read` or `:Read` it selects `Read` in the function header. Follow `Read` there to open the signature or hover to read it. References to `Read2` include `Read{k}` in the headers that use it with `k = 2`. When `signature: src.Cell:bytes` supplies the opening in `fn read(src)`, the link selects `src`. Hover uses the type supplied by the signature, even when a local layout has the same name.

In `if try invoke read(x: x, value: value, code: why)`, **Go to Definition**
on the first `value` selects the named result in the header of `read`.
If the second `value` is a fresh destination, later uses in the caller
link to that second name. **Find All References** keeps the two places
separate across modules, even if the parameter list or named argument spans lines.
If `fn get<T:integer>(..First, ..Second):T` takes `x` from `First<T>` and `y` from
`Second<T>`, follow `y` in `get(x:n, y:n)` or in the body of `get` to
`Second` in that header. Follow `Second` there to read the signature.
Completion offers both inputs even before you use them in the body.
If `Inputs{k}` supplies `value{k}` to `fn read{k}(..Inputs{k}, extra{k}:word)`,
follow `value2` in `read2(value2:1, extra2:2)` to `Inputs{k}` in the
generated function's header. Follow `extra2` to `extra{k}` there.
**Find All References** on `value2` includes the full `value{k}` spelling
in the body and the label in a generated call such as `read{k}(value{k}:x,extra{k}:0)`.
Signature help shows one checked expansion. At `extra{k}:0` it highlights
the matching parameter even if the call skips an earlier defaulted input.
Definition links select the name after `fn` or `proc` even when it
matches the keyword. If `rows[i].inc(by:3)` edits an element,
references to `inc` include each call in ordinary and generated functions.
Follow `by` to the method's parameter.
In `box.n{k}(fee:3)`, follow the selector to the checked method, including
an imported one. References to each selected method include the shared
`n{k}` spelling. The `fee` label links to that method's parameter.
If two generated functions both take `seed:word`, searching from `seed:`
in `relay2(seed:2)` includes their shared body and only calls to `relay2`.
When you instantiate a procedure family from another source package, the
generated call and its named arguments link to the family's header in that package.
In a project, two files can each instantiate a private `go1` from the same
family. **Find All References** on either call includes the shared header
and only calls to that file's instance. When a file in the same package
instantiates the family, you can also follow a place or local worker in
the family's body. A private instance remains visible in the file that
instantiated it.

In `` h.`my-id`(`true`: x) ``, follow `` `my-id` `` to the procedure
and `` `true` `` to its parameter. References to that parameter exclude
the Boolean literal `true`. In `` if ready then 1 else `else` ``, only
the last word refers to a parameter named `` `else` ``. Accepting a
completion keeps the qualifier and any comments before the selected name.
If you select the full procedure name, completion quotes the alias and
selector as needed, as in `` `my-lib`.`from_bits` ``.

In a procedure with a [qualified input group](../../surface/SYNTAX.md#share-a-signature-across-procedures)
such as `..left:Point`, type `left.` to see its members. Hover over
`left.x` to see the checked type. Use **Go to Definition** on `left`
or `x` in `left.x` to find the group in the header, even if an import
also uses the name `left`. If `left.x` holds a record, select a field
such as `n` in `left.x.n` to find that field’s declaration.
If a procedure uses a whole signature, as in `proc sum: Tally`, and
`Tally` includes the frame `%Counter`, **Go to Definition** on a field
supplied by that frame opens `Tally` in the procedure header. A local
place with the same name shadows the field inside its block.

For a method on a place or array element, `meters[i].read(step)` links to
the procedure the compiler selected, even when an alias has its own
method. In a project this includes private procedures visible in the
current file. Signature help shows the receiver and highlights the
parameter for `step`. In `if try`, it also tracks destinations after
omitted inputs. **Find All References** includes calls through the receiver.
If the method returns a record, type `meters[i].read(step).` to see its
fields. In `(meters[i].read(step)).total`, **Go to Definition** on
`total` opens the field of the selected method’s result. In a `static for`
body such as `xs[i].{pick}(step).out{k}`, **Find All References** on a
result field includes the shared site when a worker selects that field.

## Typed holes

A marker such as `??send` asks what fits at that point in a draft. Try this procedure with two exits. On refusal, the caller gets the owner back in `x`. On success, the owner moves from `x` to `y`.

Run `vive holes` with the wheel or `./vive holes` with a built checkout. Use `./dev holes` to build the checkout server before the query.

```sh
draft=$(mktemp -d)
cat > "$draft/route.vive" <<'VIVE'
fn route(take x:owner, flag:bool) -> y:owner ! x
  if flag
    fail ??keep
  else
    return ??send
VIVE

vive holes "$draft/route.vive"
vive holes "$draft/route.vive" --fill send 'move x'
vive holes "$draft/route.vive" --fill send 'move x' --fill keep x
```

| Query | What to look for in the JSON |
| --- | --- |
| Inspect both holes | In `holes`, the completion for `keep` is `x` and the completion for `send` is `move x`. |
| Fill `send` | `keep` is the remaining hole. The result has `"status":"incomplete"` and `"admitted":false`. |
| Fill both | The compiler checks the complete procedure and returns `"status":"complete"`, `"admitted":true`, an empty `holes` array and two proposed `edits`. |

Each command starts from the saved draft and tries all its fills together in memory. Apply the edits to the source to build it. Both complete and incomplete queries exit 0. A rejected fill exits 2 with the compiler's `reason` on stderr.

For a standalone file, add `--core-library FILE` to select its Core provider. For a package file, add `--project DIR` and any `--feature NAME` arguments. If a feature adds a source file, the caller still needs any required import to see its procedures in the suggestions. In the editor, completions and `vive/holes` use the session’s source context, including unsaved provider edits.

Give each hole a unique name within its file. A bare `??` gets its one-based line and column as a name, such as `3:12`.

Replace a whole expression or statement. In an `fn`, a hole can supply the entire `return` or `fail` payload, the right-hand side of an assignment such as `row.box.count = ??n`, or the body after `=>`. For example, `pub fn score(n:word):word => ??body` offers `n`. To ask for a call argument, first bind it with a type, as in `x:i16 := ??seed`. Then use `x` in the call. The initializer can still read an outer `x`. Use ordinary quoted names in a hole’s destination, as in `` box.`a-b` = ??answer `` or `` `saved-id`:word := ??seed ``.

For a variant result, suggestions qualify a case if its name needs quotes or selects a built-in operation. For instance, if you import the variant as `Flag`, choose `` Flag.`some-id`(x) `` or `Flag.clz(x)` to construct that case. A suggested procedure call uses backticks if the bare name would select a case or built-in operation.

Read `expected` for the destination name, type, any named interval's `bounds` and required loan origins. An anonymous result has an empty `name`, even if an input is called `result`. Inspect `owners`, `heldGrants`, `requirements` and `places` for resources and bindings in scope. Each slot lists `typePermissions` and whether it must be live on success (`requiredLive.ok`) or refusal (`requiredLive.err`). The [call inspection guide](../../core/design/checked-declarations.md#inspect-a-call) explains these fields.

In VS Code, put the cursor after `??send` and run **Trigger Suggest**. Accept `move x` to replace the whole marker. The server sends the marker as `filterText` and ranks the choices with `sortText`.

In a task scope, `places` maps a visible observation to its ticket in `slots`. A payload hole can suggest `await child` for one result or a matching tuple. At a return or refusal, the suggestion must also settle every pending observation. A whole-statement hole can offer a standalone `await child` when every result may be dropped.

Other completions list matching locals, moves and loans first, followed by literals, members, constructors and single calls. Suggested expressions quote keywords and hyphenated names, as in `` id(`my-id`) ``. For a single integer, the server suggests the value closest to zero in the expected range. When both zero and one fit, it offers both. For several scalar results, the server tries a tuple such as `false, 1` or a repeated literal such as `..0`. A word result can also use a collection’s `len`, `capacity` or `stride`, or a variant’s `tag`, when that member is readable. For a record, the same field can supply a scalar `src.value` or a loan `&src.value` depending on the required type and origin. Through a single readable nested record, the server also tries paths such as `&entry.state.key` and `map.cells.len`. A shared scalar input such as `n:&i16` can supply `n` for an `i16` result.

For a record or variant, the server matches visible inputs by field name or unambiguous type. A hole for a record can offer `.(..)` when its fields have matching inputs. A variant can offer `Empty()` and `Both(p)` when `p` is a copyable record. For `Result<t.N,t.N>` and one input `n:t.N`, the choices include `Ok(n)` and `Err(n)`.

If several imports name the same type or procedure, the report uses the shortest visible spelling and breaks ties alphabetically. With `import extra (inc as z)`, a matching call appears as `z(x)`. Completions use the checked signatures of compiled dependencies, even when their source files are unavailable.

A public procedure can carry a type from a third module. When no local name is available, the package report uses a qualified name such as `pairs.types.Choice`. An opaque type keeps its constructors private.

In a frame, `Some(move item, ..)` can consume `item` and fill the remaining scalar fields by name. If this exit must consume `item`, an empty case such as `None()` will be absent. For a single-field wrapper, `move box.item` consumes the wrapper and returns its contents. When destructuring a record, suggestions prefer the local field binding. Without a local binding, a nested field keeps a source path such as `row.box.data`. Private fields stay private across imports.

At an exit, the matcher accounts for scope cleanup. For example, `with edit` restores the record after reading the return value. The matcher also restores fields opened by updates such as `box.count +%= 1` and calls such as `size(edit row.box.data)`. Inside `with move`, a bare `fail` can return the restored input. A `using` binding can release a local owner after computing the result.

The server matches call arguments by name, origin or unambiguous type and reports their [bindings and effects](../../core/design/checked-declarations.md#inspect-a-call). With `bind duplicate<owner> fresh`, a suggestion can say `duplicate(x)` while `call.procedure` names `fresh`. Use the argument markers of `duplicate`. The server checks borrowed storage, exits and requirements against `fresh`.

For a receiver binding such as `bind via<Policy,_> relay`, `call.procedure` can still name `via`. Read `call.implementation` for the fixed worker and its type arguments. An effect may stay unknown until the first concrete call is admitted. A bare argument passes its current value. If a physical worker can overwrite or consume its slot, the call supplies a private copy. The server offers that call only when the input permits copying. The suggestion names the source slot in `actual`. Inspect the admitted call to see the private operand.

With `T:integer` or `T:float`, the server can suggest reads such as `x` or `row.x`. This includes fields that permit copying, such as a `Pair<T>` declared with `derive copy`. For a `bytes@src` result, `src` lends its storage. The suggestion must respect the declared origin and access mode. A constructor prefers a copy of an editable input when the type permits copying. A local move can require you to restore that input later. If you read a field of a taken record, you may still need to move or drop the record.

For a shared-reference parameter, the server first looks for a matching live reference. It can also borrow a matching place. With `fn sum(p:&word, x:word):word => p +% x`, a hole in `fn ask(n:word):word => ??answer` can suggest `sum(&n, n)`. The call must preserve the lent place through success and refusal.

If the server can’t choose a distinct input, it can suggest a call such as `pair(x, x)`. The worker must preserve any scalar slot shared by two inputs. A repeated view must permit sharing its auxiliary bank. When one operand edits or takes `x`, a bare `x` in the same call reads its value before dispatch. A call can also copy a record or reborrow a shared reference. For an open type parameter, check the suggested call’s `requirements` for `copy` and `forget`.

The server follows existing callers through generic helpers and receiver bindings. When a caller selects `fresh`, the server checks its requirements and skips the default body’s copy requirement. A read-only owner cannot lend a `destinations<T>` field, even when only a caller reveals the field type. If a mandatory resource remains live, the server checks whether a new concrete helper call can fault before offering it. The suggestion lists the requirements still open for future callers.

An existing caller can also hold a mandatory resource or a protocol grant. A fault in your helper can leave that caller unable to unwind. The server checks parallel and isolated calls at the types each caller supplies. For `permit[lock.acquire@x]`, it follows `x` through intervening calls before offering a lock operation. A new effect inside a recursive call can make that check fail. At a return or refusal, it checks an existing `[deadlock_free]` promise. A local assignment can still need a later release.

The server skips unfinished workers, calls that can select them and calls requiring protocol grants. With `x:T` and `T:integer`, `duplicate(x)` cannot select the `owner` override. A type’s declared empty constructor appears as `..0` with its call details.

An interface member appears under its visible name, such as `View.get(p)`. The receiver can determine associated types that do not occur in the inputs or results. A direct procedure alias keeps its spelling.

If your signature includes `..left:Row`, completions can use inputs such as `left.offset` and `left.data.len`. The `places` table links qualified names to checked slots. When the caller provides the callee’s grouped inputs under the same names, a suggestion such as `size(..)` forwards them.

Use `--fill` to try an expression of your own. While a hole remains, the checker suspends each unfinished path at its marker. Filling a path can expose an error at a later join or caller. Only a complete draft goes through ordinary admission.

If a procedure family expands one marker into several workers, the report shows each worker’s types and effects. It offers only completion text that fits every expansion because a fill edits the template once.

If a fragment repeats `..body` within one procedure, an unfilled frame marker in that body can produce a duplicate-label error. Supply `--fill NAME TEXT` to replace the marker before expansion and check the same text at every use.

## Requests for editor clients

At an `S_CALL` diagnostic, use **Quick Fix** (`textDocument/codeAction`) to insert, replace or remove an argument’s `edit` or `move`. For example, `bump(x.n)` can become `bump(edit x.n)`. The server [returns a versioned `WorkspaceEdit`](../../proofs/lean/ViveProofs/Diagnostics/Editor/State/CodeActions.lean) only if the revised document passes with the current unsaved imports. If the caller needs permission to change or transfer `x`, update its declaration first.

Each Vive request takes a `textDocument` with the open file's `uri` and current `version`. A stale version returns an error. Positions and ranges follow LSP's zero-based lines and UTF-16 character offsets. The server evaluates proposals against the open buffers, and the client decides when to apply returned edits.

LSP messages may use literal Unicode text or JSON escapes, including UTF-16 surrogate pairs. Set `Content-Length` to the byte length of the encoded body. JSON syntax errors report a byte offset in that body. An invalid JSON-RPC message reports the field error without echoing the document.

Count UTF-16 units from the start of the line. For example, `🍋` occupies two units. The [package edit command](../../surface/EDITING.md#try-shorter-spellings-in-a-package) counts Unicode scalars from the start of the file, so the same character advances its offset by one.

| Request | Additional parameters | Result |
| --- | --- | --- |
| `vive/holes` | Optional `fills` object mapping names to replacement strings | The same hole report as the CLI, with proposed edits and ranges relative to the original buffer. Standard completion checks the same draft and computes suggestions only for the marker at the cursor. |
| `vive/inspect` | `entry` plus either `position` for a whole source line or `pc` for a zero-based Core instruction. Optional `trials` array of replacement lines. Set `shorten` to `true` to [simplify a binding, update, call or conversion](../../core/design/checked-declarations.md#inspect-a-call). | Checked state at the selected site and an independent result for each trial. Project sessions recheck affected packages. |
| `vive/checkBodyEdit` | `entry` and `text` containing the complete indented body or an inline expression starting with `=>` | A versioned workspace edit if the proposed body passes the check. For on-disk revisions, use the [body editor](../../surface/EDITING.md). |

## Other consumers

Highlighting works without the server. A typed hole such as `??send` is one placeholder. A single `?` marks an explicit refusal edge in `invoke next(result)?` or a vacant slot in `result?:word`. In `fn peek:Read => x`, `peek` is a function with a shared signature. In `import "bytes #1.vive" as b`, the `#` belongs to the path.

In a [mixed file](../../core/spec/SPEC.md#file-authored-procedures), a header ending in `= core(out)` starts an instruction block that ends at `end`. For a `proc`, the exit clauses distinguish [Core instructions](../../core/examples/owned-records.vive) from an [indented Surface body](../../core/spec/examples/typed-grants.vive), even when the inputs span several lines. In an [assembly fragment or instruction block](../../core/std/native/crc32.vive), `#16` is part of the instruction. Use the server to resolve names and check types.

Register the [grammar](syntaxes/vive.tmLanguage.json) as `source.vive` for `.vive` files in a TextMate-compatible host. The grammar assigns scopes and the theme assigns colors. With Shiki installed, run this ES module from the repository root to print highlighted HTML.

```js
import { readFile } from "node:fs/promises";
import { createHighlighter } from "shiki";

const grammar = JSON.parse(await readFile("editors/vive/syntaxes/vive.tmLanguage.json", "utf8"));
const highlighter = await createHighlighter({ langs: [grammar], themes: ["github-dark"] });
const source = await readFile("core/examples/read-span.vive", "utf8");
console.log(highlighter.codeToHtml(source, { lang: "vive", theme: "github-dark" }));
highlighter.dispose();
```

## Grammar tests

Run `npm ci --prefix editors/vive` and `npm test --prefix editors/vive` to tokenize real fixtures with VS Code's TextMate engine and Oniguruma.

## Server tests

After building `viveLsp`, run these protocol sessions for navigation, unsaved edits and mixed packages.

```sh
python3 core/tests/integration/tooling/lsp.py
python3 core/tests/integration/tooling/project_lsp.py
```

Run `./dev check tooling` for the full suite, including [typed holes](../../core/tests/integration/tooling/holes.py) and [native debugging](../../core/design/debugging.md). The debugger fixtures use Clang with its UBSan runtime and either LLDB or GDB with GNU addr2line.
