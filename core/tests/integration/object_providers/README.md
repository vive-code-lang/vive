# Typed C providers

```vive
record Window repr C align 32 bias:i16 coefficients:array<i32,2> derive copy forget

extern c make(seed:i16) -> output:Window = make_window
extern c noescape scan(p:ref<Window>, data:slice<i16>, index:u8) -> sample:i32 = scan_window
```

A native export needs an explicit grant for the module that declares the provider. The compiler emits C declarations for its fixed-width scalars, public C products and arrays. Inputs cross by value. An output pointer refers to private staging, and the selected exit determines which outputs become live. The existing word-only record output interface also remains available to its declaring module.

A `ref<T>` input becomes `const T *`. A `slice<T>` input becomes `const T *` and `size_t`. The corresponding object must have a C representation. Both loans require `noescape` and stay live on both ordinary exits. The provider must obey the declared object shape, legal values and exit dispositions, respect the borrow and return without unwinding. The grant covers those trusted provider obligations. In particular, a provider must initialize every field it promises and satisfy any integer refinements.

From `core/`, run `lake build vive nativeC` and `python3 tests/integration/object_providers/check.py`. The test links the same C worker to C11 and C++20 builds of the [client](client.c). Its provider observes an aligned object's address before and after a private box moves. It also writes to a staged result on refusal. The caller checks that this result stays unpublished. Generated `.providers.h` and `.abi.h` headers share the worker's object declarations.
