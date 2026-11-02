import {readFileSync} from "node:fs";

for (const fixture of JSON.parse(readFileSync(process.argv[2], "utf8"))) {
  const {instance} = await WebAssembly.instantiate(readFileSync(fixture.path));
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
