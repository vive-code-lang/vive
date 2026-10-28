# Copyright 2026 Vive contributors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Render the experimental typed Rust owner API for a thread-neutral provider."""
import argparse
import json
from pathlib import Path
import re


SLOT = '''
pub enum SlotCall<O, E> { Success(O), Refused(E), InvalidState }

pub struct Slot<T> {
    storage: ::std::mem::MaybeUninit<T>,
    live: ::std::primitive::bool,
}
impl<T> Slot<T> {
    pub fn empty() -> Self { Self { storage: ::std::mem::MaybeUninit::uninit(), live: false } }
    pub fn new(value: T) -> Self { Self { storage: ::std::mem::MaybeUninit::new(value), live: true } }
    pub fn is_live(&self) -> ::std::primitive::bool { self.live }
    pub fn get(&self) -> Option<&T> {
        if self.live { Some(unsafe { self.storage.assume_init_ref() }) } else { None }
    }
    pub fn get_mut(&mut self) -> Option<&mut T> {
        if self.live { Some(unsafe { self.storage.assume_init_mut() }) } else { None }
    }
    pub fn take(&mut self) -> Option<T> {
        if !self.live { return None; }
        self.live = false;
        Some(unsafe { self.storage.assume_init_read() })
    }
}
impl<T> ::std::ops::Drop for Slot<T> {
    fn drop(&mut self) {
        if self.live {
            self.live = false;
            unsafe { self.storage.assume_init_drop(); }
        }
    }
}
'''


WORD = "::std::primitive::u64"


def identifier(value):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", value):
        raise ValueError(f"invalid generated API identifier: {value}")
    if value in {"_", "crate", "self", "Self", "super"} or value.startswith("ViveEsc_"):
        return "ViveEsc_" + "_".join(str(ord(c)) for c in value)
    return "r#" + value


class RustNames:
    def __init__(self, owners):
        self.owners = {name: identifier(name) for name in owners}
        occupied = {name.removeprefix("r#") for name in self.owners.values()}

        def fresh(name):
            while name in occupied:
                name += "_"
            occupied.add(name)
            return name

        self.call = fresh("Call")
        self.bytes = fresh("__ViveBytes")
        self.slots = fresh("slots")


def tuple_of(values):
    return "(" + ", ".join(values) + ("," if len(values) == 1 else "") + ")"


def rust_path(value):
    return value if value.startswith(("::", "crate::", "self::", "super::")) else "::" + value


def generate(manifest, geometry):
    owners = {o["name"]: o for o in manifest["owners"]}
    names = RustNames(owners)
    native = {name: o for name, o in owners.items() if o["kind"] == "native"}
    has_bytes = any(s["kind"] == "bytes" for m in manifest["methods"] for s in m["slots"])
    scalars = {"@word", "@loan"} | ({"@bytes"} if has_bytes else set())
    if set(native) != set(geometry) - scalars:
        raise ValueError("native control geometry must cover exactly the generated owners")
    code = ["// Experimental conditional-Send bindings; exact thread-neutral provider/target only.",
            f"pub enum {names.call}<O, E, I> {{ Success(O), Refused(E), NoTransfer(I) }}"]
    for ty, key in ((WORD, "@word"), ("*const ::std::ffi::c_void", "@loan")):
        size, align = geometry[key]
        code += ["const _: () = {", f"    assert!(::std::mem::size_of::<{ty}>() == {size} && {size} > 0);",
                 f"    assert!(::std::mem::align_of::<{ty}>() == {align});", "};"]
    if has_bytes:
        size, align = geometry["@bytes"]
        code += ["#[repr(C)]", f"struct {names.bytes} {{ data: *const ::std::primitive::u8, len: ::std::primitive::usize }}",
                 "const _: () = {", f"    assert!(::std::mem::size_of::<{names.bytes}>() == {size});",
                 f"    assert!(::std::mem::align_of::<{names.bytes}>() == {align});",
                 f"    assert!(::std::mem::offset_of!({names.bytes}, data) == 0);",
                 f"    assert!(::std::mem::offset_of!({names.bytes}, len) == ::std::mem::size_of::<*const ::std::primitive::u8>());", "};"]
    for owner, spec in owners.items():
        if spec["kind"] == "host":
            code.append(f"pub type {names.owners[owner]} = {rust_path(spec['rust_type'])};")
    for host in manifest["hosts"]:
        ty = rust_path(host["rust_type"])
        code += ["const _: () = {", "    fn admitted<T: ::std::marker::Sized + ::std::marker::Unpin + 'static>() {}",
                 f"    let _ = admitted::<{ty}>;", f"    assert!(::std::mem::size_of::<{ty}>() == {host['size']} && {host['size']} > 0);",
                 f"    assert!(::std::mem::align_of::<{ty}>() == {host['alignment']});", "};"]
    code.append('unsafe extern "C" {')
    for owner in native:
        code.append(f"    fn vive_host_drop_{owner}(p: *mut ::std::ffi::c_void);")
    for method in manifest["methods"]:
        params = []
        pointer_types = {"uint64_t *": f"*mut {WORD}", "const void *": "*const ::std::ffi::c_void",
                         "const void **": "*mut *const ::std::ffi::c_void", "void *": "*mut ::std::ffi::c_void"}
        for slot in method["slots"]:
            ty = pointer_types[slot["abi"]["parameter_c_type"]]
            params.append(f"p{slot['index']}: {ty}")
        for boundary in ("symbol", "typed_symbol"):
            code.append(f"    fn {method[boundary]}({', '.join(params)}) -> ::std::primitive::u32;")
    code.append("}")
    for raw_owner, spec in native.items():
        owner = names.owners[raw_owner]
        size, align = geometry[raw_owner]
        owned = tuple_of([rust_path(t) for t in spec["host_types"]])
        code += [f"#[repr(C, align({align}))]", f"pub struct {owner} {{",
                 f"    __vive_storage: [::std::mem::MaybeUninit<::std::primitive::u8>; {size}],",
                 f"    __vive_owned: ::std::marker::PhantomData<{owned}>,",
                 "    __vive_thread: ::std::marker::PhantomData<::std::cell::Cell<()>>,", "}",
                 "const _: () = {", f"    assert!(::std::mem::size_of::<{owner}>() == {size} && {size} > 0);",
                 f"    assert!(::std::mem::align_of::<{owner}>() == {align});", "};",
                 f"impl ::std::ops::Drop for {owner} {{", "    fn drop(&mut self) {",
                 f"        unsafe {{ vive_host_drop_{raw_owner}(self.__vive_storage.as_mut_ptr().cast()) }};", "    }", "}",
                 f"impl {owner} {{"]
        for method in manifest["methods"]:
            if method["owner"] == raw_owner:
                code.extend(emit_method(method, names))
        code.append("}")
    return "\n".join(code) + "\n" + emit_slots(manifest, names)


def emit_method(method, names):
    slots, receiver = method["slots"], method["receiver"]
    mode = "static" if receiver is None else {"mut_receiver": "mut", "shared_receiver": "shared", "move_receiver": "move"}[slots[receiver]["abi"]["caller"]]
    loans = any(s["kind"] == "ref" and not s["live"] for s in slots)
    parameters = []
    if receiver is not None:
        parameters.append({"mut": "&mut self", "move": "self", "shared": "&'a self" if loans else "&self"}[mode])
    for s in slots:
        if s["live"] and s["index"] != receiver:
            ty = "&[::std::primitive::u8]" if s["kind"] == "bytes" else WORD if s["kind"] == "word" else ("&" if s["kind"] == "ref" else "") + names.owners[s["type"]]
            parameters.append(f"arg{s['index']}: {ty}")
    outcomes = {}
    for outcome in ("ok", "err"):
        outcomes[outcome] = [s for s in slots if s[outcome] and not (s["kind"] in ("ref", "bytes") and s["live"])
                             and not (s["index"] == receiver and mode == "mut")]
    outcomes["incoming"] = [s for s in slots if s["live"] and s["kind"] not in ("ref", "bytes")
                            and not (s["index"] == receiver and mode == "mut")]

    def typ(s):
        return WORD if s["kind"] == "word" else ("&'a " if s["kind"] == "ref" else "") + names.owners[s["type"]]

    result = names.call + "<" + ", ".join(tuple_of([typ(s) for s in outcomes[k]]) for k in ("ok", "err", "incoming")) + ">"
    generics = "<'a>" if loans else ""
    lines = [f"    pub fn {identifier(method['name'])}{generics}({', '.join(parameters)}) -> {result} {{"]
    pointers = []
    for s in slots:
        i = s["index"]
        local = f"__vive_s{i}"
        caller = s["abi"]["caller"]
        match caller:
            case "shared_bytes":
                lines.append(f"        let {local} = {names.bytes} {{ data: arg{i}.as_ptr(), len: arg{i}.len() }};")
                pointer = f"(&{local} as *const {names.bytes}).cast()"
            case "shared_receiver":
                pointer = "self.__vive_storage.as_ptr().cast()"
            case "mut_receiver":
                pointer = "self.__vive_storage.as_mut_ptr().cast()"
            case "shared_host":
                pointer = f"(arg{i} as *const {names.owners[s['type']]}).cast()"
            case "shared_control":
                pointer = f"arg{i}.__vive_storage.as_ptr().cast()"
            case "host_input" | "control_input" | "move_receiver":
                original = "self" if caller == "move_receiver" else f"arg{i}"
                lines.append(f"        let mut {local} = ::std::mem::ManuallyDrop::new({original});")
                pointer = f"(&mut *{local} as *mut {names.owners[s['type']]}).cast()" if caller == "host_input" else f"{local}.__vive_storage.as_mut_ptr().cast()"
            case "word_input":
                lines.append(f"        let mut {local} = arg{i};")
                pointer = f"&mut {local}"
            case "word_output" | "loan_output" | "host_output" | "control_output":
                ty = WORD if caller == "word_output" else "*const ::std::ffi::c_void" if caller == "loan_output" else names.owners[s["type"]]
                lines.append(f"        let mut {local} = ::std::mem::MaybeUninit::<{ty}>::uninit();")
                pointer = f"{local}.as_mut_ptr()" + (".cast()" if caller in ("host_output", "control_output") else "")
            case _:
                raise ValueError(f"unsupported admitted ABI caller {caller}")
        pointers.append(pointer)
    lines.append(f"        let __vive_status = unsafe {{ {method['typed_symbol']}({', '.join(pointers)}) }};")
    lines.append("        match __vive_status {")
    for outcome, status, variant in (("err", 1, "Refused"), ("ok", 2, "Success")):
        values = []
        for s in outcomes[outcome]:
            local = f"__vive_s{s['index']}"
            if s["kind"] == "ref":
                values.append(f"unsafe {{ &*{local}.assume_init().cast::<{names.owners[s['type']]}>() }}")
            elif not s["live"]:
                values.append(f"unsafe {{ {local}.assume_init() }}")
            elif s["kind"] in ("owner", "host"):
                values.append(f"::std::mem::ManuallyDrop::into_inner({local})")
            else:
                values.append(local)
        lines.append(f"            {status} => {names.call}::{variant}({tuple_of(values)}),")
    lines += ["            _ => ::std::process::abort(),", "        }", "    }"]
    return lines


def emit_slots(manifest, names):
    result = [f'pub mod {names.slots} {{', SLOT, "pub struct Access<'a, T>(&'a mut T);", "pub fn on<T>(value: &mut T) -> Access<'_, T> { Access(value) }"]
    for method in manifest['methods']:
        slots, receiver = method['slots'], method['receiver']
        if receiver is not None and slots[receiver]['abi']['caller'] == 'move_receiver':
            continue
        if any(s['kind'] == 'ref' and not s['live'] for s in slots):
            continue
        owned = [s for s in slots if s['index'] != receiver and s['kind'] in ('owner', 'host')]
        if not owned:
            continue
        owned_ids = {s['index'] for s in owned}
        params, pointers, setup = [], [], []
        if receiver is not None:
            params.append('&mut self' if method['mode'] == 'mut' else '&self')
        for s in slots:
            i, caller = s['index'], s['abi']['caller']
            if i in owned_ids:
                params.append(f"slot{i}: &mut Slot<super::{names.owners[s['type']]}>")
                pointers.append(f'slot{i}.storage.as_mut_ptr().cast()')
            elif i == receiver:
                pointers.append('self.0.__vive_storage.as_mut_ptr().cast()' if method['mode'] == 'mut' else 'self.0.__vive_storage.as_ptr().cast()')
            elif caller == 'word_input':
                params.append(f'arg{i}: {WORD}')
                setup.append(f'let mut local{i} = arg{i};')
                pointers.append(f'&mut local{i}')
            elif caller == 'word_output':
                setup.append(f'let mut local{i} = ::std::mem::MaybeUninit::<{WORD}>::uninit();')
                pointers.append(f'local{i}.as_mut_ptr()')
            elif caller == 'shared_bytes':
                params.append(f'arg{i}: &[::std::primitive::u8]')
                setup.append(f'let local{i} = super::{names.bytes} {{ data: arg{i}.as_ptr(), len: arg{i}.len() }};')
                pointers.append(f'(&local{i} as *const super::{names.bytes}).cast()')
            elif caller in ('shared_host', 'shared_control'):
                params.append(f"arg{i}: &super::{names.owners[s['type']]}")
                pointers.append(f"(arg{i} as *const super::{names.owners[s['type']]}).cast()" if caller == 'shared_host' else f'arg{i}.__vive_storage.as_ptr().cast()')
            else:
                raise ValueError((method['name'], caller))
        words = {edge: [s for s in slots if s['kind'] == 'word' and s[edge]] for edge in ('ok','err')}
        types = ', '.join(tuple_of([WORD for _ in words[edge]]) for edge in ('ok','err'))
        lines = [f"impl<'a> Access<'a, super::{names.owners[method['owner']]}> {{", f"    pub fn {identifier(method['name'])}({', '.join(params)}) -> SlotCall<{types}> {{"]
        tests = [f"slot{s['index']}.live != {str(s['live']).lower()}" for s in owned]
        lines.append('        if ' + ' || '.join(tests) + ' { return SlotCall::InvalidState; }')
        lines.extend('        ' + s for s in setup)
        lines.append(f"        let status = unsafe {{ super::{method['typed_symbol']}({', '.join(pointers)}) }};")
        lines.append('        match status {')
        for edge, status, variant in (('err',1,'Refused'),('ok',2,'Success')):
            lines.append(f'            {status} => {{')
            lines.extend(f"                slot{s['index']}.live = {str(s[edge]).lower()};" for s in owned)
            values = [f"local{s['index']}" if s['live'] else f"unsafe {{ local{s['index']}.assume_init() }}" for s in words[edge]]
            lines.append(f"                SlotCall::{variant}({tuple_of(values)})")
            lines.append('            },')
        lines.extend(['            _ => ::std::process::abort(),', '        }', '    }', '}'])
        result.append('\n'.join(lines))
    result.append('}')
    return '\n'.join(result) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thread-neutral-provider", action="store_true", required=True,
                        help="assert that the linked allocator and drop provider permit cross-thread owner transfer")
    parser.add_argument("manifest", type=Path)
    parser.add_argument("geometry", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    geometry = {}
    for line in args.geometry.read_text().splitlines():
        owner, size, align = line.split()
        geometry[owner] = (int(size), int(align))
    manifest = json.loads(args.manifest.read_text())
    args.output.write_text(generate(manifest, geometry))


if __name__ == "__main__":
    main()
