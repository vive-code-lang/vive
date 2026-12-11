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
  const numbers = tokenize("1..16 - 1.5e-3 + 2E4");
  contains(numbers, "16", "constant.numeric.integer.vive");
  contains(numbers, "1.5e-3", "constant.numeric.float.vive");
  contains(numbers, "2E4", "constant.numeric.float.vive");
  const bits = tokenize("pub flip(view data:words) -> u8 => ~u8(data[0]);");
  contains(bits, "words", "storage.type.vive");
  contains(bits, "~", "keyword.operator.vive");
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
  assert.ok(assembly.some(token => /#\d/.test(token.text) &&
    token.scope === "meta.embedded.line.assembly.vive"));
});

test("Public imports end before compact signatures and generic declarations", () => {
  const tokens = tokenize("pub imports channel next-row # note\nsignature Read(x:i16): i16\nfn peek: Read = x");
  contains(tokens, "imports", "keyword.control.import.vive");
  contains(tokens, "channel", "entity.name.namespace.vive");
  contains(tokens, "next-row", "entity.name.namespace.vive");
  contains(tokens, "Read", "entity.name.type.vive");
  contains(tokens, "i16", "storage.type.vive");
  contains(tokens, "peek", "entity.name.function.vive");
  contains(tokenize("fn size<T> rows:T[] -> n:word = rows.len"), "size", "entity.name.function.vive");
});

test("Provider paths preserve quoted comment markers", () => {
  const tokens = tokenize('providers ../lib/utf8 "bytes #1.vive" # implementations');
  contains(tokens, "providers", "keyword.control.import.vive");
  contains(tokens, "../lib/utf8", "entity.name.namespace.vive");
  contains(tokens, "bytes #1.vive", "string.quoted.double.vive");
  contains(tokens, "# implementations", "comment.line.number-sign.vive");
});

test("The exit clause distinguishes grouped Core entries from braced frames", () => {
  const grouped = tokenize(example("core/spec/examples/borrowed-fields.vive"));
  contains(grouped, "bytes.read", "support.function.vive");
  contains(grouped, "err", "keyword.control.vive");
  const spaced = tokenize("proc count(n:word) ok  (=) err (=) { return ok; }\nfn after():word = 3;");
  contains(spaced, "after", "entity.name.function.vive");
  const tokens = tokenize(example("core/tests/integration/source_forms/frame_places.vive"));
  contains(tokens, "invoke", "keyword.control.vive");
  contains(tokens, "rotate", "entity.name.function.vive");
  contains(tokens, "<<%", "keyword.operator.vive");
});

test("Nested Surface blocks and comments keep their scopes inside a Core procedure", () => {
  const tokens = tokenize(`proc choose in val x:word out?:word ok = out err =
surface {
  if x == 0 { return 0; }
  /* }
end
  */
  return x;
}
end
proc read in val x:word out?:word ok = out err =
  call choose x out ?
  return ok
end`);
  contains(tokens, "end", "comment.block.vive");
  contains(tokens, "if", "keyword.control.vive");
  contains(tokens, "call", "keyword.control.vive");
});

test("Holes keep their names without consuming call or slot markers", () => {
  const tokens = tokenize(`fn send(take x:word)
  if x fail
  return
fn use(take x:word) -> word
  if !try send(move x) fail ??keep
  return next()?
proc next in result?:word ok result err -
  ??
end`);
  contains(tokens, "try", "keyword.control.vive");
  contains(tokens, "move", "storage.modifier.vive");
  contains(tokens, "fail", "keyword.control.vive");
  contains(tokens, "??keep", "constant.other.placeholder.vive");
  contains(tokens, "??", "constant.other.placeholder.vive");
  assert.equal(tokens.filter(t => t.text === "?" && t.scope === "keyword.operator.vive").length, 2);
});
