"""Bind the ordinary C exports of a Vive library with ctypes."""
import ctypes as C
from contextlib import contextmanager
import json


_SCALARS = {
    "bool": C.c_bool, "size_t": C.c_size_t, "unsigned char": C.c_ubyte,
    **{f"{prefix}{width}_t": getattr(C, f"c_{prefix}{width}")
       for prefix in ("int", "uint") for width in (8, 16, 32, 64)},
}


class View(C.Structure):
    """Address and element count of a borrowed window or slice. Keep the lender live."""
    _fields_ = [("data", C.c_void_p), ("len", C.c_size_t)]


class Reader(C.Structure):
    """A borrowed Vive record. Keep its owner live and unchanged while using it."""
    _fields_ = [("value", C.c_void_p), ("domain", C.c_void_p)]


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
        self._spellings = spellings = document["types"]
        self.signatures = {name: tuple(spellings[i] for i in row)
                           for name, row in document["functions"].items()}
        self._aliases = document.get("aliases", {})
        self._fields = document.get("results", {})
        self._fields.update(document.get("objects", {}))
        self._types = dict(_SCALARS, vv_bytes=View, vv_mutbytes=View, vv_slice=View)
        self._owners = {}
        if names := document.get("owners"):
            layouts = ((C.c_size_t * 3) * len(names)).in_dll(library, "vv_owners_" + symbol)
            drop_type = self._disposer()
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
                    # Snapshot fields carry integer bits. Keep the payload opaque
                    # and reproduce its C alignment up to the readiness byte.
                    if align <= C.alignment(C.c_uint64):
                        payload = f"uint{8 * align}_t [{offset // align}]"
                        self._fields[name] = [("_value", payload), ("ready", "uint8_t")]
            for alias, target in self._aliases.items():
                if target in names:
                    self._owners[alias.split("_", 2)[2]] = self._owners[target.split("_", 2)[2]]
        for name, layout in (types or {}).items():
            self._types[self._canonical(name)] = layout

    def _disposer(self):
        prototype = C.PYFUNCTYPE if isinstance(self.library, C.PyDLL) else C.CFUNCTYPE
        return prototype(None, C.c_void_p)

    def _canonical(self, name: str) -> str:
        # Qualifiers and array dimensions belong to the spelling around the typedef.
        if not self._aliases:
            return name
        return " ".join(self._aliases.get(part, part) for part in name.split(" "))

    @property
    def owner_types(self):
        return tuple(self._owners)

    def _callback_type(self, spelling):
        name = self._canonical(spelling)
        if name in self._types:
            ty = self._types[name]
            if isinstance(ty, _OwnerArgument):
                return Reader if ty.shared else C.c_void_p
            return ty
        bare = name.removeprefix("const ").removeprefix("struct ")
        if bare != name:
            return self._callback_type(bare)
        if name.endswith("*"):
            item = name[:-1].rstrip()
            if item in self._fields or item in self._types or item.endswith("*"):
                return C.POINTER(self._callback_type(item))
            return C.c_void_p
        return self.ctype(name)

    def _field(self, t):
        if isinstance(t, list):
            return C.CFUNCTYPE(*(self._callback_type(self._spellings[i]) for i in t))
        return self.ctype(t)

    def ctype(self, name: str):
        """Resolve a C spelling, constructing records and callbacks on first use."""
        name = self._canonical(name)
        if name in self._types:
            return self._types[name]
        if name.endswith("*"):
            return C.c_void_p
        if name.startswith("vv_read_"):
            return Reader
        if name.endswith("]"):
            item, count = name[:-1].rsplit(" [", 1)
            return self.ctype(item) * int(count)
        label = name.removeprefix("struct ")
        if label.startswith(("vv_take_", "vv_buffer_take_", "vv_slot_take_")):
            if name != label:
                return self.ctype(label)
            fields = [("store", C.c_void_p), ("drop", self._disposer())]
        else:
            # ctypes calls from_param before passing a record by value.
            fields = [("field_from_param" if k == "from_param" else k, self._field(t))
                      for k, t in self._fields[name]]
        record = type(label, (C.Structure,), {"_fields_": fields})
        return self._types.setdefault(name, record)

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
            result, *args = map(self.ctype, signature)
        except KeyError as e:
            raise TypeError(f"Supply a ctypes type for {e.args[0]} when binding {symbol}") from None
        if release_gil is not None:
            prototype = C.CFUNCTYPE if release_gil else C.PYFUNCTYPE
            return prototype(result, *args)((symbol, self.library))
        fn = self.library[symbol]
        fn.restype = result
        fn.argtypes = args
        return fn
