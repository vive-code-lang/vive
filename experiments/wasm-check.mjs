import {readFileSync} from "node:fs";
import {deepStrictEqual} from "node:assert";

for (const fixture of JSON.parse(readFileSync(process.argv[2], "utf8"))) {
  const {instance} = await WebAssembly.instantiate(readFileSync(fixture.path));
  if (fixture.exports) {
    const functions = Object.keys(instance.exports).filter(key => typeof instance.exports[key] === "function");
    deepStrictEqual(functions.sort(), fixture.exports.sort(), `${fixture.path} exports`);
  }
  for (const {entry, args, expected} of fixture.cases) {
    let actual;
    try {
      actual = String(instance.exports["bl_fn_" + entry](...args.map(BigInt)));
    } catch (error) {
      if (!(error instanceof WebAssembly.RuntimeError) || expected !== null) throw error;
      actual = null;
    }
    if (actual !== expected) throw new Error(`${fixture.path} ${entry}(${args}): ${actual} != ${expected}`);
  }
}
