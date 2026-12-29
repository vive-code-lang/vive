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

  const inline = tokenize(example("core/tests/integration/native_assembly/segments.vive"));
  contains(inline, "|", "punctuation.section.embedded.vive");
  contains(inline, "fallback", "entity.name.label.vive");
  contains(inline, "read_word", "entity.name.function.vive");
});

test("Surface and numeric expressions keep operators, domains and function names distinct", () => {
  const tokens = tokenize(example("surface/spec/examples/sum.vive"));
  contains(tokens, "Count", "entity.name.type.vive");
  contains(tokens, "sum_to", "entity.name.function.vive");
  contains(tokens, "..=", "keyword.operator.vive");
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
  const bits = tokenize("fn flip(data:word[]):u8 => ~u8(data[0])");
  contains(bits, "word", "storage.type.vive");
  contains(bits, "~", "keyword.operator.vive");
});

test("Surface numbers keep the longest complete prefix while typing", () => {
  const trace = tokenize(example("core/bench/deque-filter/trace.vive"));
  contains(trace, "0b0101", "constant.numeric.integer.vive");
  contains(trace, "++", "keyword.operator.vive");

  // These incomplete tokens follow the compiler's SurfaceLexer cases.
  for (const suffix of ["", " "]) {
    const tokens = tokenize("mask2 0x 0b2 0b1_02 0b10_01..=0xF_F 1e+ 0xa_" + suffix);
    contains(tokens, "mask2", "variable.other.vive");
    contains(tokens, "..=", "keyword.operator.vive");
    assert.deepEqual(tokens.filter(t => t.scope === "constant.numeric.integer.vive").map(t => t.text),
      ["0", "0", "0b1_0", "2", "0b10_01", "0xF_F", "1", "0xa"]);
  }
});

test("Only flat integer tables and Core words accept consecutive 0X digits", () => {
  const rows = example("core/tests/integration/source_forms/table_rows/data.vive");
  const tokens = tokenize(rows + `
# The nested table continues past a blank line and a comment.
    0X00FF 0b10_01 1_0 0X1_F 0B11
  fn after():word => 0XAB
codes Edge = Last=0X1
table columns_only
  columns n:u8
  0X2
table floats f32
  0X3
pub proc bits in out?:word ok out err -
  xor out 0X0f 0xF0
  set out 0b11
  set out 0xF_F
  return ok
end`);
  contains(tokens, "after", "entity.name.function.vive");
  const integers = tokens.filter(t => t.scope === "constant.numeric.integer.vive").map(t => t.text);
  assert.deepEqual(integers.filter(s => /^0[XB]/.test(s)), ["0X00FF", "0X0f"]);
  for (const n of ["0x1_01", "0b10", "0b10_01", "1_0", "0xF0"]) assert.ok(integers.includes(n), n);
  for (const n of ["0b11", "0xF_F"]) assert.ok(!integers.includes(n), n);
});

test("Code selection, call updates and byte indexes keep their operators", () => {
  const codes = tokenize(example("core/tests/integration/source_forms/column_predicates.vive"));
  contains(codes, "::", "keyword.operator.vive");
  contains(codes, "Ready", "entity.name.constant.vive");
  contains(tokenize("return Mode::if"), "if", "entity.name.constant.vive");
  const fold = tokenize(example("core/std/fold.vive"));
  contains(fold, ".=", "keyword.operator.vive");
  contains(fold, "view", "storage.type.vive");
  const search = tokenize(example("core/std/byte_search.vive"));
  contains(search, "@", "keyword.operator.vive");
  contains(search, "end", "variable.other.vive");
  contains(search, "--", "keyword.operator.vive");
  assert.equal(tokenize("return n--1").filter(t => t.text === "-").length, 2);
});

test("quotes, comments and embedded assembly preserve their lexical boundaries", () => {
  const tokens = tokenize(String.raw`table octets u8
  b"#//\x00\"" # trailing comment`);
  contains(tokens, "#//", "string.quoted.double.vive");
  contains(tokens, "\\x00", "constant.character.escape.vive");
  contains(tokens, '\\"', "constant.character.escape.vive");
  contains(tokens, "# trailing comment", "comment.line.number-sign.vive");
  const assembly = tokenize(example("core/std/native/crc32.vive"));
  contains(assembly, "  subs x10, x10, #1", "meta.embedded.line.assembly.vive");
  contains(assembly, "    mov x15, #4", "meta.embedded.line.assembly.vive");
  contains(assembly, "instructions", "keyword.control.vive");
  contains(assembly, "crc32_ieee_update", "entity.name.function.vive");
});

test("Imports preserve quoted paths and end before signatures", () => {
  const tokens = tokenize(`pub import std.words (total)
import "bytes #1.vive" as b (id) # helpers
signature Read(x:i16):i16
fn peek:Read => x
fn size<T>(rows:T[]):word => rows.len`);
  contains(tokens, "import", "keyword.control.import.vive");
  contains(tokens, "std.words", "entity.name.namespace.vive");
  contains(tokens, "bytes #1.vive", "string.quoted.double.vive");
  contains(tokens, "# helpers", "comment.line.number-sign.vive");
  contains(tokens, "Read", "entity.name.type.vive");
  contains(tokens, "i16", "storage.type.vive");
  contains(tokens, "peek", "entity.name.function.vive");
  contains(tokens, "size", "entity.name.function.vive");
});

test("Family names and quoted identifiers retain their roles", () => {
  const family = tokenize("pub family Make name\n  pub fn name(x:word):word => x\ninstantiate Make(copy)");
  contains(family, "instantiate", "keyword.control.vive");
  assert.equal(family.filter(t => t.text === "Make" && t.scope === "entity.name.function.vive").length, 2);
  const quoted = tokenize("fn `try`(x:word):word => x\nfn f(`if`:word):word => `try`(`if`)");
  assert.equal(quoted.filter(t => t.text === "`try`" && t.scope === "entity.name.function.vive").length, 2);
  contains(quoted, "`if`", "variable.other.vive");
});

test("Escaped backticks do not terminate a name or expose comment markers", () => {
  const name = "`a\\`b`";
  const tokens = tokenize(`import lib.${name}
type ${name} = word
const ${name} = 1
pub proc ${name}() ok() err()
  invoke lib.${name}()
  return ok
fn run(${name}:word):word => ${name}<${name}>(${name})
pub proc worker in x:word ok x err -
  ${name}: call lib.${name} x ?
  return ok
end
asm fn ${name}(x:word):word`);
  contains(tokens, `lib.${name}`, "entity.name.namespace.vive");
  contains(tokens, name, "entity.name.type.vive");
  contains(tokens, name, "entity.name.constant.vive");
  contains(tokens, name, "entity.name.label.vive");
  contains(tokens, name, "variable.other.vive");
  const functions = tokens.filter(t => t.scope === "entity.name.function.vive").map(t => t.text);
  assert.deepEqual(functions, [name, `lib.${name}`, "run", name, "worker", `lib.${name}`, name]);

  const quoted = "`a\\`#//b`";
  const partial = "`unfinished\\`#";
  const places = tokenize(`@${quoted} %${quoted}.ready \`even\\\\\` # outside
return ${partial}
fn next():word => 1`);
  contains(places, `@${quoted}`, "variable.language.vive");
  contains(places, `%${quoted}.ready`, "variable.language.vive");
  contains(places, "# outside", "comment.line.number-sign.vive");
  contains(places, partial, "variable.other.vive");
  contains(places, "next", "entity.name.function.vive");
});

test("Declaration names, place names and access modes depend on context", () => {
  contains(tokenize(example("core/spec/examples/host.vive")), "host", "storage.type.vive");
  const names = tokenize(`domain host = 0..=9
domain move = 1
domain view = 2
domain record = 3
import lib.types as host
pub fn run(x:host.N):host.Reply => host.choose(x)`);
  for (const name of ["host", "move"]) contains(names, name, "entity.name.type.vive");
  for (const name of ["view", "record"]) {
    assert.ok(!names.some(t => t.text === name && t.scope === "entity.name.type.vive"), name);
  }
  contains(names, "host", "variable.other.vive");
  assert.ok(!names.some(t => t.text === "host" && t.scope === "storage.modifier.vive"));
  const modes = tokenize("signature<T> edit: vec:Vector<T>\nfn use(edit: word):word => edit");
  contains(modes, "edit", "storage.modifier.vive");
  contains(modes, "edit", "variable.other.vive");
  const calls = tokenize(example("core/tests/integration/source_forms/logical_calls.vive"));
  contains(calls, "edit", "storage.modifier.vive");
  contains(calls, "view", "variable.other.vive");
  contains(calls, "@pair", "variable.language.vive");
});

test("Grouped exit lists keep indented procedure bodies in Surface", () => {
  const spaced = tokenize("proc count(n:word) ok (=) err (=)\n  return\nfn after():word => 3");
  contains(spaced, "after", "entity.name.function.vive");
  const foreign = tokenize(example("core/spec/examples/borrowed-rust-boundaries.vive"));
  contains(foreign, "external", "entity.name.function.vive");
  const grants = tokenize(example("core/spec/examples/typed-grants.vive"));
  contains(grants, "@tx", "variable.language.vive");
  contains(grants, "%Message.empty", "variable.language.vive");
  const tokens = tokenize(example("core/tests/integration/source_forms/frame_places.vive"));
  contains(tokens, "invoke", "keyword.control.vive");
  contains(tokens, "rotate", "entity.name.function.vive");
  contains(tokens, "<<%", "keyword.operator.vive");
});

test("Core instructions follow a multiline header through comments to end", () => {
  for (const header of ["pub fn f(\n  x:word\n):word = core(out)", "pub proc f(\n  x:word, out?:word) ok = out err ="]) {
    const tokens = tokenize(header + `
  /*
end
  */
  set out x
  return ok
end
fn after():word => 3`);
    contains(tokens, "end", "comment.block.vive");
    contains(tokens, "set", "support.function.vive");
    contains(tokens, "after", "entity.name.function.vive");
  }
});

test("Holes keep their names without consuming call or slot markers", () => {
  const tokens = tokenize(`fn send(take x:word)
  if x != 0 fail
  return
fn use(take x:word) -> result:word
  if !try send(move x) fail ??keep
  invoke next(result)?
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
