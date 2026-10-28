# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ctypes as C
import json
import sys


def load_diagnostic(path):
    diagnostic = C.CDLL(str(path)).vive_natural_json_syntax_error
    diagnostic.argtypes = [C.c_char_p, C.c_size_t, C.c_void_p, C.c_size_t,
                           C.c_void_p, C.c_size_t, C.POINTER(C.c_uint64)]
    diagnostic.restype = C.c_bool
    return diagnostic


def diagnose(diagnostic, source, capacity=16384, workspace=4096):
    work = C.create_string_buffer(workspace)
    out = C.create_string_buffer(capacity)
    written = C.c_uint64()
    if diagnostic(source, len(source), work, workspace, out, capacity, C.byref(written)):
        return out.raw[:written.value]
    return None


def main(diagnostic):
    prefix = "failed to parse document JSON: "
    for body, message in [
        (b'{"x":[true,]}', 'cannot parse JSON: cannot parse object: cannot parse object value: '
                          'cannot parse array: cannot parse array value: cannot parse number: '
                          'unexpected char: "]"; unparsed tail: "]}"'),
        (b'{"x":[true', 'cannot parse JSON: cannot parse object: cannot parse object value: '
                        'cannot parse array: unexpected end of array; unparsed tail: ""'),
        (b'{"x":', 'cannot parse JSON: cannot parse object: cannot parse object value: '
                   'cannot parse empty string; unparsed tail: ""'),
        (b'{} xyz', 'unexpected tail: "xyz"'),
    ]:
        entity = diagnose(diagnostic, body)
        assert entity.endswith(b"\n") and json.loads(entity) == {"error": prefix + message}
        assert diagnose(diagnostic, body, len(entity) - 1) is None
        assert diagnose(diagnostic, body, len(entity)) == entity
    for body in [b'{}', b'{"x":[-3.5,false]}\n', b'{"x":01}', b'{"x":1-2}', b' ' * 4096 + b'{']:
        assert diagnose(diagnostic, body) is None


if __name__ == "__main__":
    main(load_diagnostic(sys.argv[1]))
    print("Nested syntax contexts, tails, bounded output and permissive-number fallback passed")
