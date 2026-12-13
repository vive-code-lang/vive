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

`map_anonymous(size)?` owns a writable, private, demand-zero mapping. Use `mapped_bytes_mut(edit region)?` to write and `mapped_bytes(&region)?` to read. `trim_pages(edit region, end)?` releases the suffix starting at a page boundary. It retains the full mapping on refusal. `discard_pages(window, lazy)?` applies `MADV_FREE` when `lazy` is nonzero and `MADV_DONTNEED` otherwise. Lend an anonymous mapping window that starts at a page boundary and ends at a page boundary or the mapping's end. The kernel acts on entire pages. On Linux, `read_pagemap(&region, page_size, values)?` reads native pagemap entries into a writable byte view. The [POSIX provider](../runtime/host_storage.c) keeps native flags, feature definitions and system calls together.

`zero_heap(count, stride)?` owns a zero-filled `calloc` block. `new_heap(size)?` requests at least one byte and leaves initialization to the caller. `resize_heap(edit owner, size)?` retains the allocation if resizing fails. The owner exposes its base address for implementing a private region with an alignment prefix or a separate logical length.

For buffered files, `open_binary_z(path)?` owns a `FILE*`. `read_item(&stream, output)?` fills a writable byte view from the current position. `read_from_start(&stream, output)?` first seeks to the beginning. A short read may leave a prefix in the output. Use `seek_end` and `stream_position` to measure the file. A failed tell reports the unsigned representation of `-1L`. Read `last_errno()?` immediately after a failed open or seek to obtain its error number. [Buffered streams](native/host_files.vive)

## Protect shared host state

```vive
fn increment(lock:&Mutex)
  using held := hold_mutex(lock)?
  increment_shared_counter()?
```

`new_mutex()?` owns a default POSIX mutex. The initialized mutex stays at the same address when its owner moves. `hold_mutex(lock)?` borrows that owner through the returned guard. Dropping the guard unlocks the mutex, including when the protected operation refuses. Drop the owner after the last user has finished. [Mutex module](native/mutex.vive)

To place the mutex in an existing allocation, call `size alignment = mutex_layout()?` and reserve that many bytes at the reported alignment. `new_mutex_at(address)?` initializes those bytes and returns the same `Mutex` owner. Keep the backing at this address until that owner is dropped. Its drop destroys the mutex and leaves the bytes available for reuse. If initialization refuses, the caller retains the storage.

When you need the native error number, use `token code = lock_mutex(lock)?`. If `code` is nonzero, `system_message(code)?` copies its diagnostic into an owned byte buffer. On success, keep the mutex owner alive until the same thread calls `unlock_mutex(token)?`. To put that responsibility in a scope, use `using hold := adopt_mutex(token)?`. `end_mutex(edit hold)?` releases it early and leaves the hold empty.

## Publish immutable bytes on demand

`make_once_bytes(count)?` creates independent slots. `peek_once(&table, i)?` loads the current publication with acquire ordering. `load_once(&table, i, &source, &request)?` calls the source when a slot is empty. The loader rechecks the slot under its lock before starting work. The source receives a reference to the writer that holds this lock. Different slots can load concurrently. A loader may reenter a published slot. A recursive load of the same empty slot would wait for its own lock. [Publication module](native/once_bytes.vive)

```vive
fn read_payload(source:&Source, path:&buffer<u8>, writer:&OnceWriter)
  using stream := open_binary_z(path[..])?
  seek_end(&stream)?
  size := stream_position(&stream)?
  using bytes := allocate_bytes(size)?
  output := edit_bytes(edit bytes)?
  read_from_start(&stream, output)?
  publish_bytes(writer, edit bytes)?

impl ByteSource<buffer<u8>> for Source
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

Each scope determines whether it needs deterministic arithmetic. In a
scope that needs it, Vive restores the controls after each host call.
In an integer-only scope, one host call can change the controls for
the next. Wrap a sequence of such calls in its own scope to let them
share those changes while keeping the enclosing arithmetic deterministic.
See the [nested scope example](../tests/integration/packages/native_services/client.vive).

Use `expand WithSavedFP` to start with the incoming controls and
keep exception flags raised inside the scope. The matching typed call
is `with_saved_fp(edit worker)?`. Both forms restore the caller's
controls on success, refusal and fault. If the worker needs deterministic
arithmetic, the caller must already supply default controls.

The fragments capture ordinary values. For a worker borrowing explicit views, bind them in `extern c noescape default_fp fn scoped_run(edit dst:mutbytes, src:bytes) = vv_with_default_fp via run_one(dst, src)` and select `default_fp.h` for the declaring module. Native C++ callers can place `vive::default_fp_scope` in the scope that may unwind. [Native driver](../runtime/default_fp.h)

## Reference-counted native storage

[Shared pins](native/shared_pin.vive) keep a mobile value at a stable address across native calls. Clients grant `native/shared_pin` for both foreign calls and regions. `new_body(move value)?` consumes the value on both exits and returns one strong handle on success. For an identity needed before construction, `reserve_body<T>()?` creates a move-only pending token. Its `.handle` is the future identity and `body_address(pending.handle)?` is the aligned storage address. An optional power-of-two alignment increases the natural alignment. `reserve_body_with_tail<T>(size alignment)?` returns the pending token and the raw address of an aligned region after the value. The region has the requested byte size and lives through disposal of the value. Size zero returns a zero tail address. `publish_body(move pending, move value)?` initializes the reserved location without an allocation. Dropping an unpublished token releases its allocation.

Use `build_body` when the producer can fill the reserved storage directly. The builder borrows its captured inputs. On success, you receive the strong handle and its payload address. On refusal, the pending allocation is released. The [native services test](../tests/integration/packages/native_services/client.vive) builds a pinned row with a stored closure.

```vive
let builder:BodyBuilder<ResidentRow> = fn
  return ResidentRow(serial ..0)
using builder
id address := build_body(move pending, &builder)?
```

`shared_body<T>(&handle)?` borrows the published value, with its reference rooted at the held pin. Publication fixes the address, so reading it through that pin needs no atomic operation. The reference counts remain atomic. When the owner holds an independently selected address, use `read_body<T>(&anchor, handle)?` with an anchor that retains the selected pin for the duration of the read.

A raw `word` handle carries no lifetime or type evidence. Hold a strong reference from before the first projection through the last use, and supply the exact stored type. The caller provides synchronization and keeps all relevant storage live during a callback. Retaining a handle protects lifetime. Use `pin_retain(handle)?` to make another strong reference and `pin_drop(handle)?` to release it. A private, one-word record with `dispose via pin_drop` makes this release automatic. `pin_readers(handle)?` observes the strong count at the instant of the read.

`pin_weaken(handle)?` obtains an independently owned weak reference to the control block. `pin_promote(weak)?` returns a new strong reference or zero if the value has expired. `pin_release_weak(weak)?` releases the weak reference. Both `pin_release_weak(0)` and `pin_drop(0)` succeed without touching storage. The last strong release disposes the value, then releases the implicit weak reference. Where finalization must wait until a borrowed call has unwound, use `pin_retire(handle)?` to release the strong reference immediately. A true result transfers the sole duty to call `pin_dispose(handle)?`. During this interval the body is accessible to the retiring caller and weak promotion returns zero.

For separately allocated payloads, pass their address as the final argument to `publish_body` and a lifetime token as the stored value. Projections resolve the supplied address. Final disposal drops the token in its original storage. The token must keep the identified payload live until finalization and settle its ownership then. This lets weak references outlive a large payload while keeping only the small control block.
