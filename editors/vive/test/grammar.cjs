const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { before, test } = require("node:test");
const oniguruma = require("vscode-oniguruma");
const { INITIAL, Registry } = require("vscode-textmate");
const extension = require("../package.json");

let grammar;
before(async () => {
  await oniguruma.loadWASM(fs.readFileSync(require.resolve("vscode-oniguruma/release/onig.wasm")));
  const [{ path: grammarPath, scopeName }] = extension.contributes.grammars;
  const registry = new Registry({
    onigLib: Promise.resolve({
      createOnigScanner: patterns => new oniguruma.OnigScanner(patterns),
      createOnigString: text => new oniguruma.OnigString(text),
    }),
    loadGrammar: async () => require(path.resolve(__dirname, "..", grammarPath)),
  });
  grammar = await registry.loadGrammar(scopeName);
});

function tokenize(source) {
  let state = INITIAL;
  return source.split("\n").flatMap(line => {
    const { tokens, ruleStack } = grammar.tokenizeLine(line, state);
    state = ruleStack;
    return tokens.map(({ startIndex, endIndex, scopes }) => ({
      text: line.slice(startIndex, endIndex),
      scope: scopes.at(-1),
    }));
  });
}

function contains(tokens, text, scope) {
  assert.ok(tokens.some(token => token.text === text && token.scope === scope),
    `Expected ${JSON.stringify(text)} to have scope ${scope}`);
}

function example(file) {
  return fs.readFileSync(path.resolve(__dirname, "../../..", file), "utf8");
}

test("Core scopes follow procedure syntax, including generic calls and inline labels", () => {
  const tokens = tokenize(example("core/examples/owned-records.vive"));
  contains(tokens, "vector_init", "entity.name.function.vive");
  contains(tokens, "owner.store", "support.function.vive");
  contains(tokens, "drop_entry", "entity.name.label.vive");

  const inline = tokenize("proc main in @tx ok @tx err @tx\nnext: channel.close-tx\nend");
  contains(inline, "@tx", "variable.language.vive");
  contains(inline, "next", "entity.name.label.vive");
  contains(inline, "channel.close-tx", "support.function.vive");
});

test("Surface and numeric expressions keep operators, domains and function names distinct", () => {
  const tokens = tokenize(example("surface/spec/examples/sum.vive"));
  contains(tokens, "Count", "entity.name.type.vive");
  contains(tokens, "sum_to", "entity.name.function.vive");
  contains(tokens, "..", "keyword.operator.vive");
  contains(tokens, ":=", "keyword.operator.vive");
  contains(tokenize(example("examples/prototype/kernel.vive")), "square", "entity.name.function.vive");
  const expr = tokenize("return x-y/* return\nstill a comment */+0x1_F;");
  contains(expr, "-", "keyword.operator.vive");
  contains(expr, " return", "comment.block.vive");
  contains(expr, "0x1_F", "constant.numeric.integer.vive");
});

test("quotes, comments and embedded assembly preserve their lexical boundaries", () => {
  const tokens = tokenize(String.raw`table octets u8
  "#//\x00\"" # trailing comment
end`);
  contains(tokens, "#//", "string.quoted.double.vive");
  contains(tokens, "\\x00", "constant.character.escape.vive");
  contains(tokens, '\\"', "constant.character.escape.vive");
  contains(tokens, "# trailing comment", "comment.line.number-sign.vive");
  const assembly = tokenize(example("core/std/native/crc32.vive"));
  assert.ok(assembly.some(token => token.text.includes("cmp x10, #8") &&
    token.scope === "meta.embedded.line.assembly.vive"));
});

test("Grouped file imports highlight each stem and end at the physical row", () => {
  const tokens = tokenize("imports channel next-row # note\nfn use()");
  contains(tokens, "imports", "keyword.control.import.vive");
  contains(tokens, "channel", "entity.name.namespace.vive");
  contains(tokens, "next-row", "entity.name.namespace.vive");
  contains(tokens, "use", "entity.name.function.vive");
});
