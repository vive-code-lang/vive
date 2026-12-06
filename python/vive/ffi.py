"""Bind the ordinary C exports of a Vive library with ctypes."""
import ctypes as C
import json


_SCALARS = {
    "bool": C.c_bool, "size_t": C.c_size_t,
    **{f"{prefix}{width}_t": getattr(C, f"c_{prefix}{width}")
       for prefix in ("int", "uint") for width in (8, 16, 32, 64)},
}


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
        self._types = {**_SCALARS, **pointers, **(types or {})}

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
