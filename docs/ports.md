# Porting DefraDB, FFmpeg and SQLite to Vive

Each project pins its Vive compiler in its own repository. Start with the project's README to build and test the integration.

| Project | What you can run |
| --- | --- |
| [DefraDB](https://github.com/vive-code-lang/defradb) | Run a local document service and query it over HTTP, or build the upstream Rust database with selected query and storage operations implemented in Vive. |
| [FFmpeg](https://github.com/vive-code-lang/ffmpeg) | Convert, inspect or play media with the standalone tools. To use a Vive codec, filter or format in upstream FFmpeg, enable its provider when configuring the build. |
| [SQLite](https://github.com/vive-code-lang/sqlite) | Prepare, step and finalize statements through a checked Vive library. Vive tracks which connection owns each statement, and the system SQLite library executes the SQL. |

## Port an operation

Start at a public call where you can observe the result. Run the upstream implementation and the Vive implementation on the same input, including a case where the operation fails. Compare the return value, the data the caller can still use and any effects already visible. The [native code guide](research/native-code-boundary.md) traces a media header from an FFmpeg callback to a checked Vive procedure and back.

For your own C or C++ build, [stage a Vive package](../python/README.md#stage-sources-for-a-c-or-c-build) with generated C and headers. For a C or Rust caller, see [native workers and bindings](../core/tools/native.md).
