"""Bind the ordinary C exports of a Vive library with ctypes."""
import ctypes as C
from contextlib import contextmanager
import json


_SCALARS = {
    "bool": C.c_bool, "size_t": C.c_size_t,
    **{f"{prefix}{width}_t": getattr(C, f"c_{prefix}{width}")
       for prefix in ("int", "uint") for width in (8, 16, 32, 64)},
}


class _Reader(C.Structure):
    _fields_ = [("value", C.c_void_p), ("domain", C.c_void_p)]


class _Owner:
    def __init__(self, library, layout):
        size, align, offset = layout
        self._lib = library
        self._layout = layout
        self._storage = C.create_string_buffer(size + align - 1)
        addr = C.addressof(self._storage)
        addr += -addr % align
        self._address = C.c_void_p(addr)
        self._reader = _Reader(addr, addr + offset)

    def close(self):
        if self._address:
            drop = C.c_void_p.from_address(self._reader.domain)
            if drop:
                prototype = C.PYFUNCTYPE if isinstance(self._lib, C.PyDLL) else C.CFUNCTYPE
                release = prototype(None, C.c_void_p)(drop.value)
                drop.value = None
                release(self._address)
            self._address.value = None


class _OwnerArgument:
    def __init__(self, layout, shared):
        self.layout, self.shared = layout, shared

    def from_param(self, value):
        if not isinstance(value, _Owner):
            return (_Reader if self.shared else C.c_void_p).from_param(value)
        if value._layout is not self.layout or not value._address:
            raise TypeError("expected an open owner of the declared type from these bindings")
        return value._reader if self.shared else value._address


class Bindings:
    """Read the signature table from the same library that supplies the functions."""

    def __init__(self, library: C.CDLL, symbol: str, *, types=None):
        self.library = library
        data = C.c_uint8.in_dll(library, symbol)
        document = json.loads(C.string_at(C.addressof(data)))
        spellings = document["types"]
        self.signatures = {name: tuple(spellings[i] for i in row)
                           for name, row in document["functions"].items()}
        pointers = {name: C.c_void_p for name in spellings if name.endswith("*")}
        self._types = {**_SCALARS, **pointers}
        self._owners = {}
        if names := document.get("owners"):
            layouts = ((C.c_size_t * 3) * len(names)).in_dll(library, "vv_owners_" + symbol)
            for name, row in zip(names, layouts):
                label = name.removeprefix("vv_owned_")
                layout = tuple(row)
                self._owners[label] = layout
                self._types[name + " *"] = _OwnerArgument(layout, False)
                self._types["vv_read_" + label] = _OwnerArgument(layout, True)
        self._types.update(types or {})

    @property
    def owner_types(self):
        return tuple(self._owners)

    @contextmanager
    def owner(self, name: str):
        """Lend a vacant, immovable carrier to this scope. Dispose any value still live on exit."""
        state = _Owner(self.library, self._owners[name])
        try:
            yield state
        finally:
            state.close()

    def bind(self, symbol: str, *, release_gil: bool | None = None):
        """Return a ctypes function. By default the library handle controls the GIL."""
        signature = self.signatures[symbol]
        try:
            result, *args = map(self._types.__getitem__, signature)
        except KeyError as e:
            raise TypeError(f"Supply a ctypes type for {e.args[0]} when binding {symbol}") from None
        if release_gil is not None:
            prototype = C.CFUNCTYPE if release_gil else C.PYFUNCTYPE
            return prototype(result, *args)((symbol, self.library))
        fn = self.library[symbol]
        fn.restype = result
        fn.argtypes = args
        return fn
