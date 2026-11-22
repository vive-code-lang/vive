# Vive documentation

Start with the [Surface quick start](../surface/README.md) to check, run or build a program. Surface lowers its supported source profiles to [Core](../core/README.md). Core checks each procedure and can interpret it or compile it to native code. The root numeric frontend is a separate research control.

## Working with Vive

| I want to… | Go to |
| --- | --- |
| Understand a language rule | [Surface specification](../surface/spec/SPEC.md) for source rules and implemented profiles; [Core specification](../core/spec/SPEC.md) for admission, execution and model boundaries. |
| Build a program or call it from a host | [Surface executables and exports](../surface/BUILDING.md) for source programs; [Core native workers](../core/tools/native.md) for C and Rust consumers of Core. |
| Run a complete application | [Durable key-value server](../examples/durable-kv/README.md) for source and a client, [package guide](../core/design/packages.md) for builds and tests. |
| Inspect native behavior | [Debugging and profiling](../core/design/debugging.md), [target support and release checks](spec/CPU.md). |
| Find code or choose a test | [Repository architecture and test map](repository-architecture.md). |
| Resume development | [Surface checkpoint](../surface/STATE.md) and [plan](../surface/PLAN.md), or [Core plan](../core/PLAN.md). |
| Work across the compiler boundary | [Surface–Core interface](../surface/CORE_INTERFACE.md) and [Core design](../core/DESIGN.md). |
| Use a library or port | [Surface library](../surface/std/README.md), [Core library](../core/std/README.md), [DefraDB](../ports/defradb/README.md), or [FFmpeg](../ports/ffmpeg/README.md). |
| Measure performance | [Benchmark suite](../benchmarks/README.md). |
| Investigate a proposal or past result | [Research index](research/README.md), [Surface research](../surface/RESEARCH.md), [benchmark history](../benchmarks/README.md#historical-performance-evidence), or the [original feasibility atlas](vive/index.md). |
| Contribute or maintain documentation | [Contributor instructions](../AGENTS.md), [contributor workflow](agent-coordination.md), [spec maintenance](spec/README.md), and [artifact publishing and restoration](artifacts/README.md). |
| Set up tools or artwork | [Language server and editor grammar](../editors/vive/README.md) or [interface design and visual identity](design/DESIGN.md). Run `./vive docs` for the local atlas. |

## Which document to update

Change the guide that owns the command or API. Put an unfinished design in its layer plan or the [research index](research/README.md). For dated measurements and frozen inputs, follow the [evidence storage guide](artifacts/README.md).
