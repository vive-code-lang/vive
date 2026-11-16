<picture>
  <source media="(prefers-reduced-motion: reduce) and (prefers-color-scheme: dark)" srcset="assets/brand/readme/vive-readme-dark.png">
  <source media="(prefers-reduced-motion: reduce)" srcset="assets/brand/readme/vive-readme-light.png">
  <source media="(prefers-color-scheme: dark)" srcset="assets/brand/readme/vive-readme-dark.gif">
  <img src="assets/brand/readme/vive-readme-light.gif" alt="Vive. Keep the vision. Skip the syntax. Your ideas didn't ask you to learn another programming language. Linked golden Yuzus in dark glasses dance with white mobility canes." width="1280">
</picture>

<p align="center"><strong>A programming language for AI agents.</strong><br>Your ideas didn't ask you to learn another programming language.</p>

Vive pairs compact source with explicit contracts and compiler checks. You direct what gets built; agents work with the source.

<p align="center">
  <a href="surface/README.md">Get started</a> &nbsp; / &nbsp;
  <a href="surface/spec/SPEC.md">Surface spec</a> &nbsp; / &nbsp;
  <a href="core/spec/SPEC.md">Core spec</a> &nbsp; / &nbsp;
  <a href="surface/PLAN.md">Roadmap</a>
</p>

<p align="center"><img src="assets/brand/readme/humans-sign.svg" alt="A playful sign: Humans, step away from the code. Big ideas welcome. No semicolon experience required." width="480"><br><sub>Our mascots don't read the code either. They're here for the jive.</sub></p>

## Let your agent cook.

*We'll bring the zest.*

Install Python 3.11+ for the build driver and the [pinned Lean toolchain](core/README.md#try-it), then check a Surface program.

```sh
git clone https://github.com/vive-code-lang/vive.git
cd vive
./dev build
./surface/vive check surface/spec/examples/sum.vive
./surface/vive api surface/spec/examples/sum.vive --entry sum_to
```

The example sums the integers from 1 to its input. To run it or build a native executable, follow the [Surface quick start](surface/README.md).

## Built so far

- **Surface** checks numeric domains, local inference, structured control flow and copyable records and outcomes within its supported profiles.
- **Core** checks procedures and ownership, runs a reference interpreter and compiles checked SSA to native C. Rust callers can use generated bindings.
- **Cross-layer tests** take Surface source through Core admission and compare reference and native behavior.

Vive is experimental. The full language and production compiler are still in development.

## For the curious

Use the [documentation map](docs/README.md) to find library guides, compiler internals and the research archive. Contributors can start with [AGENTS.md](AGENTS.md).

<details>
<summary>Open the local atlas</summary>

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
./vive docs
```

Then open [localhost:8787](http://localhost:8787).

</details>

---

<p align="center"><strong>Made for agents. Rooting for you.</strong></p>

<p align="center"><a href="docs/README.md">Documentation</a> &middot; <a href="LICENSE">Apache 2.0 with LLVM exception</a> &middot; <a href="docs/design-identity.md">Design identity &amp; assets</a></p>
