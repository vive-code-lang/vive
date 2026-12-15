<picture>
  <source media="(prefers-reduced-motion: reduce) and (prefers-color-scheme: dark)" srcset="assets/brand/readme/vive-readme-dark.png">
  <source media="(prefers-reduced-motion: reduce)" srcset="assets/brand/readme/vive-readme-light.png">
  <source media="(prefers-color-scheme: dark)" srcset="assets/brand/readme/vive-readme-dark.gif">
  <img src="assets/brand/readme/vive-readme-light.gif" alt="Vive. Keep the vision. Skip the syntax. Your ideas didn't ask you to learn another programming language. Linked golden Yuzus in dark glasses dance with white mobility canes." width="1280">
</picture>

<p align="center"><strong>A programming language for AI agents.</strong><br>Your ideas didn't ask you to learn another programming language.</p>

In Vive, a procedure declares which data it borrows, which data it changes and what the caller gets back on success or refusal. A coding agent can ask the compiler for that contract while editing a call. Vive is experimental.

<p align="center">
  <a href="docs/first-program.md">First program</a> &nbsp; / &nbsp;
  <a href="https://vive-code-lang.github.io/vive/">Documentation</a> &nbsp; / &nbsp;
  <a href="surface/spec/SPEC.md">Surface spec</a> &nbsp; / &nbsp;
  <a href="core/spec/SPEC.md">Core spec</a>
</p>

<p align="center"><img src="assets/brand/readme/humans-sign.svg" alt="A playful sign: Humans, step away from the code. Big ideas welcome. No semicolon experience required." width="480"><br><sub>Our mascots don't read the code either. They're here for the jive.</sub></p>

## Run a program

Install Python 3.11 or newer, the [pinned Lean toolchain](core/README.md#try-it) and a C compiler. Build the tools from the checkout.

```sh
git clone https://github.com/vive-code-lang/vive.git
cd vive
./dev build
```

The [example](surface/spec/examples/sum.vive) adds the integers from 1 through its input. Call it with 10.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/sum.vive --entry sum_to --inputs 10
```

```json
{"status":"ok","result":55}
```

In the [first program tutorial](docs/first-program.md), you’ll replace the loop with a formula and find the first input that makes an intermediate value exceed its declared range.

## Build with Vive

- Write functions and procedures in [Surface](surface/README.md). [Core](core/README.md) checks ownership and calls, runs a reference interpreter, and generates C for native builds.
- Build an executable or library from [packages](core/design/packages.md). The [key-value server](examples/durable-kv/README.md) combines sockets, concurrent workers and crash recovery.
- Use the [Python wheel](python/README.md) to compile a library or generate C for an existing build. Check the [target guide](docs/spec/CPU.md) for supported configurations.

<details>
<summary>Read the documentation locally</summary>

```sh
make setup
./vive docs
```

Open [localhost:8787](http://localhost:8787). The manual includes the language references and the research atlas.

</details>

---

<p align="center"><strong>Made for agents. Rooting for you.</strong></p>

<p align="center"><a href="docs/README.md">Documentation</a> &middot; <a href="LICENSE">Apache 2.0 with LLVM exception</a> &middot; <a href="docs/design-identity.md">Design identity &amp; assets</a></p>
