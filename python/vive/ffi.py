"""Bind the ordinary C exports of a Vive library with ctypes."""
import ctypes as C
from contextlib import contextmanager
import json


_SCALARS = {
    "bool": C.c_bool, "size_t": C.c_size_t,
    **{f"{prefix}{width}_t": getattr(C, f"c_{prefix}{width}")
       for prefix in ("int", "uint") for width in (8, 16, 32, 64)},
}


class View(C.Structure):
    """Address and element count of a borrowed window or slice. Keep the lender live."""
    _fields_ = [("data", C.c_void_p), ("len", C.c_size_t)]


class Reader(C.Structure):
    """A borrowed Vive record. Keep its owner live and unchanged while using it."""
    _fields_ = [("value", C.c_void_p), ("domain", C.c_void_p)]


class _Types(dict):
    def __missing__(self, name):
        if name.endswith("*"):
            return C.c_void_p
        if name.startswith("vv_read_"):
            return Reader
        if name in ("vv_bytes", "vv_mutbytes", "vv_slice"):
            return View
        raise KeyError(name)


class _Owner:
    __slots__ = ("_lib", "_layout", "_storage", "_address", "_reader", "_state", "_drop_type")

    def __init__(self, library, layout):
        storage, align, offset, self._drop_type = layout
        self._lib = library
        self._layout = layout
        self._storage = storage()
        addr = C.addressof(self._storage)
        addr += -addr % align
        self._address = C.c_void_p(addr)
        domain = addr + offset
        self._reader = Reader(addr, domain) if self._drop_type else None
        self._state = (C.c_void_p if self._drop_type else C.c_uint8).from_address(domain)

    @property
    def live(self):
        """Whether this carrier currently owns a value."""
        return bool(self._state)

    def close(self):
        if self._state:
            value = self._state.value
            self._state.value = 0
            if self._drop_type:
                self._drop_type(value)(self._address)
        self._address.value = None


class _OwnerArgument:
    __slots__ = ("layout", "shared")

    def __init__(self, layout, shared):
        self.layout, self.shared = layout, shared

    def from_param(self, value):
        if not isinstance(value, _Owner):
            return (Reader if self.shared else C.c_void_p).from_param(value)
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
        self._results = document.get("results", {})
        self._types = _Types(_SCALARS)
        self._owners = {}
        if names := document.get("owners"):
            layouts = ((C.c_size_t * 3) * len(names)).in_dll(library, "vv_owners_" + symbol)
            prototype = C.PYFUNCTYPE if isinstance(library, C.PyDLL) else C.CFUNCTYPE
            drop_type = prototype(None, C.c_void_p)
            for name, (size, align, offset) in zip(names, layouts):
                _, kind, label = name.split("_", 2)
                owned = kind == "owned"
                layout = (C.c_char * (size + align - 1), align, offset, drop_type if owned else None)
                self._owners[label] = layout
                self._types[name + " *"] = address = _OwnerArgument(layout, False)
                if owned:
                    self._types["vv_read_" + label] = _OwnerArgument(layout, True)
                else:
                    self._types["const " + name + " *"] = address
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
            name = signature[0]
            if name in self._results and name not in self._types:
                fields = [(k, self._types[t]) for k, t in self._results[name]]
                self._types[name] = type(name.removeprefix("struct "), (C.Structure,), {"_fields_": fields})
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
