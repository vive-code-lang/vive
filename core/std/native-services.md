# Native storage and floating-point scopes

These modules keep platform handles in move-only owners. A loan ends before its owner can move, change or be released. Select the modules and the matching grants from the [example manifest](../tests/integration/packages/native_services/vive.toml). The [Surface workers](../tests/integration/packages/native_services/client.vive) and [C caller](../tests/integration/packages/native_services/client.c) exercise file lifetime, concurrent publication and nested floating-point scopes.

## Map a file

```vive
fn open_data(path:bytes) -> region:FileMapping
  using file := open_descriptor_z(path)?
  size regular := regular_size(&file)?
  guard regular
  return map_descriptor(&file, size)?
```

`path` lends the pathname, including its terminating zero byte, for the open call. `open_descriptor_z` requests a read-only, close-on-exec descriptor. `regular_size` reports the byte length and whether the descriptor names a regular file. The private read-only mapping owns its pages after the descriptor closes. `file_bytes(&region)?` lends the mapped bytes until their last use. Keep the file long enough for every mapped read. A zero-length mapping follows the host's `mmap` result. [Storage module](native/host_storage.vive)

`map_anonymous(size)?` owns a writable, private, demand-zero mapping. Use `mapped_bytes_mut(edit region)?` to write and `mapped_bytes(&region)?` to read. `trim_pages(edit region, end)?` releases the suffix starting at a page boundary. It retains the full mapping on refusal. `discard_pages(edit window, lazy)?` applies `MADV_FREE` when `lazy` is nonzero and `MADV_DONTNEED` otherwise. Lend an anonymous mapping window that starts at a page boundary and ends at a page boundary or the mapping's end. The kernel acts on entire pages. On Linux, `read_pagemap` reads native pagemap entries for a mapping into caller-provided bytes. The [POSIX provider](../runtime/host_storage.c) keeps native flags, feature definitions and system calls together.

`zero_heap(count, stride)?` owns a zero-filled `calloc` block. `new_heap(size)?` requests at least one byte and leaves initialization to the caller. `resize_heap(edit owner, size)?` retains the allocation if resizing fails. The owner exposes its base address for implementing a private region with an alignment prefix or a separate logical length.

For buffered files, `open_binary_z(path)?` owns a `FILE*`. `seek_end`, `stream_position` and `read_from_start` use the host's seek, tell and single-item read operations. A failed tell reports the unsigned representation of `-1L`. Read `last_errno()?` immediately after a failed open or seek to obtain its error number. [Buffered streams](native/host_files.vive)

## Publish immutable bytes on demand

`make_once_bytes(count)?` creates independent slots. `peek_once(&table, i)?` loads the current publication with acquire ordering. `load_once(&table, i, &source, &request)?` calls the source when a slot is empty. The loader rechecks the slot under its lock before starting work. The source receives a reference to the writer that holds this lock. Different slots can load concurrently. A loader may reenter a published slot. A recursive load of the same empty slot would wait for its own lock. [Publication module](native/once_bytes.vive)

```vive
private read_payload(source:&Source, path:&buffer<u8>, writer:&OnceWriter)
  using stream := open_binary_z(path[..])?
  seek_end(&stream)?
  size := stream_position(&stream)?
  using bytes := allocate_bytes(size)?
  output := edit_bytes(edit bytes)?
  read_from_start(&stream, edit output)?
  publish_bytes(writer, edit bytes)?

impl ByteSource for Source
  type Request = buffer<u8>
  load = read_payload
```

Fill the allocation before publishing. `shrink_bytes(edit bytes, length)?` can shorten its initialized prefix, including when the allocator retains the original capacity. `publish_bytes` transfers its data to the table exactly once and empties the temporary owner. A later exit preserves that publication. Returning or refusing before publication lets the next load try again.

```vive
using entry := load_once(table, index, &source, &request)?
if !entry.region.address return 0
data := published_bytes(&entry.region)?
return data.len
```

A published empty value has a nonzero address and a zero length. The `Publication@table` anchors the read-only region to this table. Keep it live while using the lent bytes. Releasing the table destroys the initialized mutexes and each published allocation before releasing their backing storage.

## Run with the default floating-point environment

```vive
fn run_fp mode:word
  expand WithDefaultFP
    observe_fp(mode)?
```

The [scope](native/default_fp.vive) saves a native `fenv_t` on the current thread's stack, enters `FE_DFL_ENV`, calls the worker once and restores the saved state before propagating the worker's outcome. Nested calls restore the enclosing worker's state. Place this scope inside a detached interpreter scope to restore rounding, subnormal handling and exception flags before reattachment.

The fragment captures ordinary values. For a worker borrowing explicit views, bind them in `extern c noescape scoped_run(edit dst:mutbytes, src:bytes) = vv_with_default_fp via run_one(dst, src)` and select `default_fp.h` for the declaring module. Native C++ callers can place `vive::default_fp_scope` in the scope that may unwind. [Native driver](../runtime/default_fp.h)
