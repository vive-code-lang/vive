// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Compile for the target; never execute target code or assume a Rust container layout.
use std::{collections::BTreeMap, env, fs, io, path::Path, process::Command};

const QUERY: &str = r#"#![no_std]
extern crate alloc;
use alloc::{string::String, vec::Vec};
#[export_name="UNIT_string_data"] pub extern "C" fn string_data(s: &String) -> *const u8 { s.as_ptr() }
#[export_name="UNIT_string_len"] pub extern "C" fn string_len(s: &String) -> usize { s.len() }
#[export_name="UNIT_strings_data"] pub extern "C" fn strings_data(s: &Vec<String>) -> *const String { s.as_ptr() }
#[export_name="UNIT_strings_len"] pub extern "C" fn strings_len(s: &Vec<String>) -> usize { s.len() }
#[export_name="UNIT_string_size"] pub extern "C" fn string_size() -> usize { core::mem::size_of::<String>() }
#[export_name="UNIT_string_align"] pub extern "C" fn string_align() -> usize { core::mem::align_of::<String>() }
#[export_name="UNIT_strings_size"] pub extern "C" fn strings_size() -> usize { core::mem::size_of::<Vec<String>>() }
#[export_name="UNIT_strings_align"] pub extern "C" fn strings_align() -> usize { core::mem::align_of::<Vec<String>>() }
"#;

// Accept only a return of one ordinary load from the argument plus a constant byte offset.
// LLVM may also record a range assumption about that load. All other code keeps the Rust call.
fn load_offset(header: &str, body: &str, pointer: bool) -> Option<usize> {
    let argument = header.rsplit_once(')')?.0.split_whitespace().last()?;
    if !argument.starts_with('%') { return None; }
    let mut addresses = BTreeMap::from([(argument, 0_usize)]);
    let mut loaded = None;
    for line in body.lines().map(str::trim) {
        if line.is_empty() || line.ends_with(':') { continue; }
        let line = line.split(", !").next()?;
        if let Some(ret) = line.strip_prefix("ret ") {
            let (t, value) = ret.split_once(' ')?;
            return loaded.filter(|(v, _)| *v == value && (if pointer { t == "ptr" } else { matches!(t, "i16" | "i32" | "i64" | "i128") })).map(|(_, at)| at);
        }
        if line.starts_with("tail call void @llvm.assume(") || line.starts_with("call void @llvm.assume(") { continue; }
        let (dst, op) = line.split_once(" = ")?;
        if op.starts_with("icmp ") { continue; }
        if let Some(gep) = op.strip_prefix("getelementptr ") {
            let (_, operands) = gep.split_once("i8, ptr ")?;
            let (base, index) = operands.split_once(", ")?;
            let (index_ty, count) = index.split_once(' ')?;
            if !matches!(index_ty, "i32" | "i64") { return None; }
            addresses.insert(dst, addresses.get(base)?.checked_add(count.parse().ok()?)?);
        } else if let Some(load) = op.strip_prefix("load ") {
            let (t, rest) = load.split_once(", ptr ")?;
            let base = rest.split(',').next()?;
            if (if pointer { t != "ptr" } else { !matches!(t, "i16" | "i32" | "i64" | "i128") }) || loaded.is_some() { return None; }
            loaded = Some((dst, *addresses.get(base)?));
        } else {
            return None;
        }
    }
    None
}

fn offsets(ir: &str, unit: &str) -> Vec<String> {
    let mut flags = Vec::new();
    for collection in ["string", "strings"] {
        let mut pair = Vec::new();
        for role in ["data", "len", "size", "align"] {
            let name = format!("@{unit}_{collection}_{role}");
            let alias = ir.lines().find(|l| l.starts_with(&format!("{name} = ")));
            let definition = alias.and_then(|l| l.split_once(" alias "))
                .and_then(|(_, rhs)| rhs.split_once(", ptr ")).map_or(name.as_str(), |(_, rhs)| rhs.trim());
            let Some((header, body)) = ir.split("\n}\n").find_map(|block| {
                let (_, function) = block.rsplit_once("\ndefine ")?;
                let (h, body) = function.split_once('\n')?;
                h.contains(&format!("{definition}(")).then_some((h, body))
            }) else { continue };
            let fact = if matches!(role, "size" | "align") {
                body.lines().find_map(|l| l.trim().strip_prefix("ret i")?.split_once(' ')?.1.parse::<usize>().ok())
            } else {
                load_offset(header, body, role == "data")
            };
            if let Some(at) = fact {
                pair.push(format!("-DVIVE_RUST_{}_{}={at}", collection.to_uppercase(), role.to_uppercase()));
            }
        }
        if pair.len() == 4 { flags.extend(pair); }
    }
    flags
}

pub fn flags(rustc: &Path, target: &str, rustflags: &[String], out: &Path, unit: &str) -> io::Result<Vec<String>> {
    let source = out.join("vive_std_views.rs");
    let ir = source.with_extension("ll");
    fs::write(&source, QUERY.replace("UNIT_", &format!("{unit}_")))?;
    let mut command = Command::new(rustc);
    if !target.is_empty() { command.args(["--target", target]); }
    let status = command.args(rustflags).args(["--edition=2021", "--crate-type=rlib", "--crate-name", unit,
        "-Copt-level=3", "-Ccodegen-units=1", "--out-dir"]).arg(out)
        .arg(format!("--emit=llvm-ir={},link={}", ir.display(), out.join(format!("lib{unit}.rlib")).display()))
        .arg(source).status()?;
    if !status.success() { return Err(io::Error::other("compiling Rust standard-library view accessors")); }
    Ok(offsets(&fs::read_to_string(ir)?, unit))
}

#[allow(dead_code)]
pub fn cargo_flags(unit: &str) -> Vec<String> {
    let encoded = env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();
    let rustflags: Vec<_> = encoded.split('\x1f').filter(|v| !v.is_empty()).map(str::to_owned).collect();
    println!("cargo:rustc-link-search=all={}", env::var("OUT_DIR").unwrap());
    flags(Path::new(&env::var_os("RUSTC").unwrap()), &env::var("TARGET").unwrap(),
          &rustflags, Path::new(&env::var_os("OUT_DIR").unwrap()), unit).unwrap()
}

// The standalone binding builder uses the same probe as Cargo.
#[allow(dead_code)]
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    for flag in flags(Path::new(&args[0]), &args[1], &args[4..], Path::new(&args[2]), &args[3])? {
        println!("{flag}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::load_offset;

    #[test]
    fn project_a_direct_load_and_defer_other_accessors_to_rust() {
        let header = "ptr @view(ptr readonly %self) {";
        let ptr = "%at = getelementptr inbounds i8, ptr %self, i64 8";
        let load = "%value = load ptr, ptr %at, align 8";
        assert_eq!(load_offset(header, &format!("{ptr}\n{load}\nret ptr %value"), true), Some(8));
        for body in [
            format!("{ptr}\n%value = load volatile ptr, ptr %at\nret ptr %value"),
            format!("{ptr}\n{load}\n%other = call ptr @observe(ptr %value)\nret ptr %other"),
            format!("br i1 %cond, label %yes, label %no\nyes:\n{ptr}\n{load}\nret ptr %value"),
        ] {
            assert_eq!(load_offset(header, &body, true), None);
        }
    }
}
