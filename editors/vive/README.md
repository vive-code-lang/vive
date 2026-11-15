# Vive syntax highlighting

The standalone grammar in `syntaxes/vive.tmLanguage.json` highlights `.vive`
files in TextMate-compatible editors and renderers. Its scope is `source.vive`.
It recognizes Core procedure signatures, instructions, labels, capabilities
and byte literals, Surface modules and expressions, and the numeric
prototype's `fn` declarations. The grammar supplies token scopes; the editor theme supplies colors. Highlighting does not check or compile Vive source.

## VS Code

Install the packaged extension with `code --install-extension vive-syntax.vsix`
or **Extensions → Install from VSIX**. Open a `.vive` file and the language
indicator should say **Vive**. The extension contains only a language
declaration and grammar. It needs no compiler or extension runtime.

To try it directly from a Vive checkout, run this from the repository root:

```sh
code --extensionDevelopmentPath="$PWD/editors/vive" core/examples/read-span.vive
```

To build the VSIX from the repository root with Node.js 22 and npm:

```sh
stage=$(mktemp -d)
cp -R editors/vive/syntaxes editors/vive/package.json editors/vive/README.md LICENSE NOTICE "$stage/"
(cd "$stage" && npx --yes --package=@vscode/vsce@3.9.2 vsce package --no-dependencies --out vive-syntax.vsix)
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
