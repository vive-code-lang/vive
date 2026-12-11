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
LOAN = "*const ::std::ffi::c_void"
POINTER_TYPES = {"uint64_t *": f"*mut {WORD}", "const void *": LOAN,
                 "const void **": f"*mut {LOAN}", "void *": "*mut ::std::ffi::c_void"}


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
    if len(values) == 1:
        return f"({values[0]},)"
    return f"({', '.join(values)})"


def rust_path(value):
    return value if value.startswith(("::", "crate::", "self::", "super::")) else "::" + value


def generate(manifest, geometry):
    owners = {o["name"]: o for o in manifest["owners"]}
    names = RustNames(owners)
    status = manifest["status"]
    exits = (("err", status["worker_err"], "Refused"), ("ok", status["worker_ok"], "Success"))
    native = {name: o for name, o in owners.items() if o["kind"] == "native"}
    has_bytes = any(s["kind"] == "bytes" for m in manifest["methods"] for s in m["slots"])
    scalars = {"@word", "@loan"} | ({"@bytes"} if has_bytes else set())
    if set(native) != set(geometry) - scalars:
        raise ValueError("native control geometry must cover exactly the generated owners")
    code = ["// Experimental conditional-Send bindings; exact thread-neutral provider/target only.",
            f"pub enum {names.call}<O, E, I> {{ Success(O), Refused(E), NoTransfer(I) }}"]
    for ty, key in ((WORD, "@word"), (LOAN, "@loan")):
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
    by_owner = {owner: [] for owner in native}
    slot_methods = []
    for method in manifest["methods"]:
        params = ", ".join(f"p{s['index']}: {POINTER_TYPES[s['abi']['parameter_c_type']]}" for s in method["slots"])
        for boundary in ("symbol", "typed_symbol"):
            code.append(f"    fn {method[boundary]}({params}) -> ::std::primitive::u32;")
        value_method, slot_method = emit_methods(method, names, exits)
        by_owner[method["owner"]].extend(value_method)
        slot_methods.extend(slot_method)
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
        code.extend(by_owner[raw_owner])
        code.append("}")
    code.extend([f"pub mod {names.slots} {{", SLOT, "pub struct Access<'a, T>(&'a mut T);",
                 "pub fn on<T>(value: &mut T) -> Access<'_, T> { Access(value) }"])
    code.extend(slot_methods)
    code.append("}\n")
    return "\n".join(code)


def arguments(method, names, *, loans=False, slot_ids=()):
    """Render the admitted ABI in formal order, putting the Rust receiver first."""
    scope = "super::" if slot_ids else ""
    receiver = "self.0" if slot_ids else "self"
    params, setup, pointers = [], [], []
    if method["receiver"] is not None:
        params.append({"mut": "&mut self", "move": "self", "shared": "&'a self" if loans else "&self"}[method["mode"]])
    for s in method["slots"]:
        i = s["index"]
        if i in slot_ids:
            params.append(f"slot{i}: &mut Slot<super::{names.owners[s['type']]}>")
            pointers.append(f"slot{i}.storage.as_mut_ptr().cast()")
            continue
        local = f"local{i}" if slot_ids else f"__vive_s{i}"
        caller = s["abi"]["caller"]
        match caller:
            case "shared_bytes":
                ty = scope + names.bytes
                params.append(f"arg{i}: &[::std::primitive::u8]")
                setup.append(f"        let {local} = {ty} {{ data: arg{i}.as_ptr(), len: arg{i}.len() }};")
                pointer = f"(&{local} as *const {ty}).cast()"
            case "shared_receiver":
                pointer = f"{receiver}.__vive_storage.as_ptr().cast()"
            case "mut_receiver":
                pointer = f"{receiver}.__vive_storage.as_mut_ptr().cast()"
            case "shared_host" | "shared_control":
                ty = scope + names.owners[s["type"]]
                params.append(f"arg{i}: &{ty}")
                pointer = (f"(arg{i} as *const {ty}).cast()" if caller == "shared_host"
                           else f"arg{i}.__vive_storage.as_ptr().cast()")
            case "host_input" | "control_input" | "move_receiver":
                ty = names.owners[s["type"]]
                original = "self" if caller == "move_receiver" else f"arg{i}"
                if caller != "move_receiver":
                    params.append(f"{original}: {ty}")
                setup.append(f"        let mut {local} = ::std::mem::ManuallyDrop::new({original});")
                pointer = (f"(&mut *{local} as *mut {ty}).cast()" if caller == "host_input"
                           else f"{local}.__vive_storage.as_mut_ptr().cast()")
            case "word_input":
                params.append(f"arg{i}: {WORD}")
                setup.append(f"        let mut {local} = arg{i};")
                pointer = f"&mut {local}"
            case "word_output" | "loan_output" | "host_output" | "control_output":
                ty = WORD if caller == "word_output" else LOAN if caller == "loan_output" else names.owners[s["type"]]
                setup.append(f"        let mut {local} = ::std::mem::MaybeUninit::<{ty}>::uninit();")
                pointer = f"{local}.as_mut_ptr()" + (".cast()" if caller in ("host_output", "control_output") else "")
            case _:
                raise ValueError(f"unsupported admitted ABI caller {caller}")
        pointers.append(pointer)
    return ", ".join(params), setup, ", ".join(pointers)


def result_value(slot, names, local):
    if slot["kind"] == "ref":
        return f"unsafe {{ &*{local}.assume_init().cast::<{names.owners[slot['type']]}>() }}"
    if not slot["live"]:
        return f"unsafe {{ {local}.assume_init() }}"
    if slot["kind"] in ("owner", "host"):
        return f"::std::mem::ManuallyDrop::into_inner({local})"
    return local


def emit_methods(method, names, exits):
    ident = identifier(method["name"])
    slots = method["slots"]
    loans = any(s["abi"]["caller"] == "loan_output" for s in slots)
    params, setup, pointers = arguments(method, names, loans=loans)
    # Incoming borrows and the in-place receiver stay with the caller on both exits.
    returned = [s for s in slots if not s["abi"]["shared"] and s["abi"]["caller"] != "mut_receiver"]
    outcomes = {edge: [s for s in returned if s[edge]] for edge in ("ok", "err", "live")}

    def typ(s):
        return WORD if s["kind"] == "word" else ("&'a " if s["kind"] == "ref" else "") + names.owners[s["type"]]

    types = ", ".join(tuple_of([typ(s) for s in row]) for row in outcomes.values())
    generics = "<'a>" if loans else ""
    lines = [f"    pub fn {ident}{generics}({params}) -> {names.call}<{types}> {{"]
    lines.extend(setup)
    lines.append(f"        let __vive_status = unsafe {{ {method['typed_symbol']}({pointers}) }};")
    lines.append("        match __vive_status {")
    for edge, status, variant in exits:
        values = [result_value(s, names, f"__vive_s{s['index']}") for s in outcomes[edge]]
        lines.append(f"            {status:d} => {names.call}::{variant}({tuple_of(values)}),")
    lines += ["            _ => ::std::process::abort(),", "        }", "    }"]

    if loans or method["mode"] == "move":
        return lines, []
    owned = [s for s in returned if s["kind"] in ("owner", "host")]
    if not owned:
        return lines, []
    words = {edge: [s for s in outcomes[edge] if s["kind"] == "word"] for edge in ("ok", "err")}
    return lines, emit_slot_method(method, names, exits, ident, owned, words)


def emit_slot_method(method, names, exits, ident, owned, words):
    params, setup, pointers = arguments(method, names, slot_ids={s["index"] for s in owned})
    types = ", ".join(tuple_of([WORD] * len(row)) for row in words.values())
    lines = [f"impl<'a> Access<'a, super::{names.owners[method['owner']]}> {{",
             f"    pub fn {ident}({params}) -> SlotCall<{types}> {{"]
    tests = [f"slot{s['index']}.live != {str(s['live']).lower()}" for s in owned]
    lines.append("        if " + " || ".join(tests) + " { return SlotCall::InvalidState; }")
    lines.extend(setup)
    lines.append(f"        let status = unsafe {{ super::{method['typed_symbol']}({pointers}) }};")
    lines.append("        match status {")
    for edge, status, variant in exits:
        lines.append(f"            {status:d} => {{")
        for s in owned:
            lines.append(f"                slot{s['index']}.live = {str(s[edge]).lower()};")
        values = [result_value(s, names, f"local{s['index']}") for s in words[edge]]
        lines.append(f"                SlotCall::{variant}({tuple_of(values)})")
        lines.append("            },")
    lines.extend(["            _ => ::std::process::abort(),", "        }", "    }", "}"])
    return lines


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
