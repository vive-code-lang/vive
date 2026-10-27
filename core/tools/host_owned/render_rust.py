# Copyright 2026 Vive contributors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Render the experimental typed Rust owner API for a thread-neutral provider."""
import argparse
import json
from pathlib import Path
import re


def identifier(value):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", value):
        raise ValueError(f"invalid generated API identifier: {value}")
    return value


def tuple_of(values):
    return "(" + ", ".join(values) + ("," if len(values) == 1 else "") + ")"


def rust_path(value):
    return value if value.startswith(("::", "crate::", "self::", "super::")) else "::" + value


def generate(manifest, geometry):
    owners = {identifier(o["name"]): o for o in manifest["owners"]}
    native = {name: o for name, o in owners.items() if o["kind"] == "native"}
    has_bytes = any(s["kind"] == "bytes" for m in manifest["methods"] for s in m["slots"])
    scalars = {"@word", "@loan"} | ({"@bytes"} if has_bytes else set())
    if set(native) != set(geometry) - scalars:
        raise ValueError("native control geometry must cover exactly the generated owners")
    code = ["// Experimental conditional-Send bindings; exact thread-neutral provider/target only.",
            "pub enum Call<O, E, I> { Success(O), Refused(E), NoTransfer(I) }"]
    for ty, key in (("u64", "@word"), ("*const ::std::ffi::c_void", "@loan")):
        size, align = geometry[key]
        code += ["const _: () = {", f"    assert!(::std::mem::size_of::<{ty}>() == {size} && {size} > 0);",
                 f"    assert!(::std::mem::align_of::<{ty}>() == {align});", "};"]
    if has_bytes:
        size, align = geometry["@bytes"]
        code += ["#[repr(C)]", "struct __ViveBytes { data: *const u8, len: usize }",
                 "const _: () = {", f"    assert!(::std::mem::size_of::<__ViveBytes>() == {size});",
                 f"    assert!(::std::mem::align_of::<__ViveBytes>() == {align});",
                 "    assert!(::std::mem::offset_of!(__ViveBytes, data) == 0);",
                 "    assert!(::std::mem::offset_of!(__ViveBytes, len) == ::std::mem::size_of::<*const u8>());", "};"]
    for owner, spec in owners.items():
        if spec["kind"] == "host":
            code.append(f"pub type {owner} = {rust_path(spec['rust_type'])};")
    for host in manifest["hosts"]:
        ty = rust_path(host["rust_type"])
        code += ["const _: () = {", "    fn admitted<T: Sized + Unpin + 'static>() {}",
                 f"    let _ = admitted::<{ty}>;", f"    assert!(::std::mem::size_of::<{ty}>() == {host['size']} && {host['size']} > 0);",
                 f"    assert!(::std::mem::align_of::<{ty}>() == {host['alignment']});", "};"]
    code.append('unsafe extern "C" {')
    for owner in native:
        code.append(f"    fn vive_host_drop_{owner}(p: *mut ::std::ffi::c_void);")
    for method in manifest["methods"]:
        params = []
        pointer_types = {"uint64_t *": "*mut u64", "const void *": "*const ::std::ffi::c_void",
                         "const void **": "*mut *const ::std::ffi::c_void", "void *": "*mut ::std::ffi::c_void"}
        for slot in method["slots"]:
            ty = pointer_types[slot["abi"]["parameter_c_type"]]
            params.append(f"p{slot['index']}: {ty}")
        for boundary in ("symbol", "typed_symbol"):
            code.append(f"    fn {method[boundary]}({', '.join(params)}) -> u32;")
    code.append("}")
    for owner, spec in native.items():
        size, align = geometry[owner]
        owned = tuple_of([rust_path(t) for t in spec["host_types"]])
        code += [f"#[repr(C, align({align}))]", f"pub struct {owner} {{",
                 f"    __vive_storage: [::std::mem::MaybeUninit<u8>; {size}],",
                 f"    __vive_owned: ::std::marker::PhantomData<{owned}>,",
                 "    __vive_thread: ::std::marker::PhantomData<::std::cell::Cell<()>>,", "}",
                 "const _: () = {", f"    assert!(::std::mem::size_of::<{owner}>() == {size} && {size} > 0);",
                 f"    assert!(::std::mem::align_of::<{owner}>() == {align});", "};",
                 f"impl ::std::ops::Drop for {owner} {{", "    fn drop(&mut self) {",
                 f"        unsafe {{ vive_host_drop_{owner}(self.__vive_storage.as_mut_ptr().cast()) }};", "    }", "}",
                 f"impl {owner} {{"]
        for method in manifest["methods"]:
            if method["owner"] == owner:
                code.extend(emit_method(method, owners))
        code.append("}")
    return "\n".join(code) + "\n"


def emit_method(method, owners):
    slots, receiver = method["slots"], method["receiver"]
    mode = "static" if receiver is None else {"mut_receiver": "mut", "shared_receiver": "shared", "move_receiver": "move"}[slots[receiver]["abi"]["caller"]]
    loans = any(s["kind"] == "ref" and not s["live"] for s in slots)
    parameters = []
    if receiver is not None:
        parameters.append({"mut": "&mut self", "move": "self", "shared": "&'a self" if loans else "&self"}[mode])
    for s in slots:
        if s["live"] and s["index"] != receiver:
            ty = "&[u8]" if s["kind"] == "bytes" else "u64" if s["kind"] == "word" else ("&" if s["kind"] == "ref" else "") + s["type"]
            parameters.append(f"arg{s['index']}: {ty}")
    outcomes = {}
    for outcome in ("ok", "err"):
        outcomes[outcome] = [s for s in slots if s[outcome] and not (s["kind"] in ("ref", "bytes") and s["live"])
                             and not (s["index"] == receiver and mode == "mut")]
    outcomes["incoming"] = [s for s in slots if s["live"] and s["kind"] not in ("ref", "bytes")
                            and not (s["index"] == receiver and mode == "mut")]

    def typ(s):
        return "u64" if s["kind"] == "word" else ("&'a " if s["kind"] == "ref" else "") + s["type"]

    result = "Call<" + ", ".join(tuple_of([typ(s) for s in outcomes[k]]) for k in ("ok", "err", "incoming")) + ">"
    generics = "<'a>" if loans else ""
    lines = [f"    pub fn {identifier(method['name'])}{generics}({', '.join(parameters)}) -> {result} {{"]
    pointers = []
    for s in slots:
        i = s["index"]
        local = f"__vive_s{i}"
        caller = s["abi"]["caller"]
        match caller:
            case "shared_bytes":
                lines.append(f"        let {local} = __ViveBytes {{ data: arg{i}.as_ptr(), len: arg{i}.len() }};")
                pointer = f"(&{local} as *const __ViveBytes).cast()"
            case "shared_receiver":
                pointer = "self.__vive_storage.as_ptr().cast()"
            case "mut_receiver":
                pointer = "self.__vive_storage.as_mut_ptr().cast()"
            case "shared_host":
                pointer = f"(arg{i} as *const {s['type']}).cast()"
            case "shared_control":
                pointer = f"arg{i}.__vive_storage.as_ptr().cast()"
            case "host_input" | "control_input" | "move_receiver":
                original = "self" if caller == "move_receiver" else f"arg{i}"
                lines.append(f"        let mut {local} = ::std::mem::ManuallyDrop::new({original});")
                pointer = f"(&mut *{local} as *mut {s['type']}).cast()" if caller == "host_input" else f"{local}.__vive_storage.as_mut_ptr().cast()"
            case "word_input":
                lines.append(f"        let mut {local} = arg{i};")
                pointer = f"&mut {local}"
            case "word_output" | "loan_output" | "host_output" | "control_output":
                ty = "u64" if caller == "word_output" else "*const ::std::ffi::c_void" if caller == "loan_output" else s["type"]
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
                values.append(f"unsafe {{ &*{local}.assume_init().cast::<{s['type']}>() }}")
            elif not s["live"]:
                values.append(f"unsafe {{ {local}.assume_init() }}")
            elif s["kind"] in ("owner", "host"):
                values.append(f"::std::mem::ManuallyDrop::into_inner({local})")
            else:
                values.append(local)
        lines.append(f"            {status} => Call::{variant}({tuple_of(values)}),")
    lines += ["            _ => ::std::process::abort(),", "        }", "    }"]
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
