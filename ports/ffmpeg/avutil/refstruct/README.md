# Reference-counted objects and pools

FFmpeg’s RefStruct API hands callers a pointer to aligned user data with a reference header immediately before it. Surface controls allocation, clearing, reference replacement, finalization, pool acquisition and release. The C adapter accesses that native header, performs the original atomic operations, acquires the FFmpeg mutex, and invokes caller-provided callbacks.

A pool removes a cached entry while holding its mutex. If the cache is empty, it releases the mutex before initializing a fresh object, so an initializer can acquire another object from the same pool. Uninitializing the pool detaches its cache under the mutex and runs user destructors after unlocking. Outstanding references keep the pool alive until their entries return.

The public client compares all combinations of zeroing and initialization-error flags with present and absent callbacks, including callback order and payload bytes. It also exercises reference replacement, recursive allocation, simultaneous borrowers, and destruction after uninitialization.

```sh
python3 ports/ffmpeg/avutil/compare_client.py ports/ffmpeg/avutil/refstruct/check.c --stock "$BUILD/stock" --vive "$BUILD/vive" --work /tmp/vive-refstruct-check
```
