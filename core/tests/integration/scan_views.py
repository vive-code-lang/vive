"""Compare the two native scan lowerings at the same mismatch or hit."""
import os
import platform
from pathlib import Path
import subprocess
import tempfile
from packed_predicates import check_packed

CORE = Path(__file__).resolve().parents[2]
BIN = CORE / ".lake/build/bin"

DRIVER = r'''
mod ascii { include!("ascii.rs"); }
mod order { include!("order.rs"); }
mod find { include!("find.rs"); }
mod prefix { include!("prefix.rs"); }
mod rfind { include!("rfind.rs"); }
mod diff { include!("diff.rs"); }
mod fill { include!("fill.rs"); }
mod at { include!("at.rs"); }
extern "C" {
    fn vive_ascii(a: *const u8, n: usize, out: &mut u64) -> bool;
    fn vive_order(a: *const u8, n: usize, b: *const u8, m: usize, out: &mut u64) -> bool;
    fn vive_prefix(a: *const u8, n: usize, key: u64, out: &mut u64) -> bool;
    fn vive_rfind(a: *const u8, n: usize, key: u64, out: &mut u64) -> bool;
    fn vive_find(a: *const u8, n: usize, start: u64, key: u64, out: &mut u64) -> bool;
    fn vive_at(a: *const u8, n: usize, start: u64, b: *const u8, m: usize, out: &mut u64) -> bool;
}
fn main() {
    for n in [0, 3, 7, 8, 9, 63, 64, 65, 127, 128, 129, 319, 320, 321, 1025] {
        let mut data = vec![127u8; n];
        for first in (0..=n).rev() {
            if first < n { data[first] = 128; }
            let mut end = u64::MAX;
            assert!(unsafe { vive_ascii(data.as_ptr(), n, &mut end) });
            assert_eq!(end, first as u64);
            assert_eq!(ascii::evaluate(&data), Some(end));
        }
    }
    for n in [0usize,1,3,7,8,9,16,31,32,33,63] {
        let a: Vec<_> = (0..n).map(|i| (23*i+51) as u8).collect();
        for i in (0..=n+1).chain([usize::MAX]) {
            for pattern in [&a[..0], &a[..], &a[n/2..], &[0xff, 0]] {
                let matches = a.get(i..).is_some_and(|suffix| suffix.starts_with(pattern)) as u64;
                let mut out = 2;
                assert!(unsafe { vive_at(a.as_ptr(), n, i as u64, pattern.as_ptr(), pattern.len(), &mut out) });
                assert_eq!(out, matches);
                assert_eq!(at::evaluate(&a, i as u64, pattern), Some(matches));
            }
        }
        for m in [n.saturating_sub(1), n, n+1] {
            let mut b = a.clone();
            b.resize(m, 0);
            for offset in 0..=m {
                for key in [0,128,255] {
                    if offset < m { b[offset] = key; }
                    let wanted = match a.cmp(&b) {
                        std::cmp::Ordering::Less => 0, std::cmp::Ordering::Equal => 1, _ => 2,
                    };
                    assert_eq!(order::evaluate(&a,&b), Some(wanted));
                    let mut got = 99;
                    assert!(unsafe { vive_order(a.as_ptr(),n,b.as_ptr(),m,&mut got) } && got==wanted);
                }
                if offset < n && offset < m { b[offset] = a[offset]; }
            }
        }
        for key in 0..=256u64 {
            let wanted = a.iter().rposition(|&x| u64::from(x)==key).unwrap_or(n) as u64;
            assert_eq!(rfind::evaluate(&a,key),Some(wanted));
            let mut got = 99;
            assert!(unsafe { vive_rfind(a.as_ptr(),n,key,&mut got) } && got==wanted);
        }
        for key in [0u64,127,255,256] {
            let mut bytes = vec![key as u8; n];
            for at in 0..=n {
                if at < n { bytes[at] ^= 1; }
                let want = if key < 256 { at as u64 } else { 0 };
                let mut got = 99;
                assert_eq!(prefix::evaluate(&bytes,key),Some(want));
                assert!(unsafe { vive_prefix(bytes.as_ptr(),n,key,&mut got) } && got==want);
                if at < n { bytes[at] ^= 1; }
            }
        }
        for start in [0,1,7,n as u64,u64::MAX] {
            for key in [0u64,51,255,256,u64::MAX] {
                let wanted = a.iter().enumerate().find(|(i,x)| *i as u64>=start && u64::from(**x)==key)
                    .map_or(n, |(i,_)| i) as u64;
                assert_eq!(find::evaluate(&a,start,key),Some(wanted));
                let mut got = 99;
                assert!(unsafe { vive_find(a.as_ptr(),n,start,key,&mut got) } && got==wanted);
            }
        }
        let base = vec![255; n];
        assert_eq!(fill::evaluate(&base, 256), None);
        assert_eq!(diff::evaluate(&base, &vec![255; n+1]), None);
        for first in 0..=n {
            let mut data = base.clone();
            let last = (first + n) / 2;
            if first < n { data[first] = 0; data[last] = 127; }
            let want = Some((first as u64, (last + 1).min(n) as u64));
            assert_eq!(diff::evaluate(&data, &base), want);
            assert_eq!(fill::evaluate(&data, 255), want);
        }
    }
}
'''


def main():
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        check_packed(CORE, out)
        roots = {
            "byte_scans": [("ascii_prefix_length", "ascii")],
            "byte_order": [("byte_compare", "order")],
            "byte_io": [("bytes_at", "at")],
            "byte_search": [("byte_find", "find"), ("byte_rfind", "rfind"), ("byte_trim_start", "prefix")],
            "byte_difference": [("byte_difference_bounds", "diff"), ("byte_unequal_bounds", "fill")],
        }
        rust = CORE / "tools/rust_host.py"
        bindings, objects = [], []
        for module, entries in roots.items():
            source = CORE / "std" / f"{module}.vive"
            pairs = [arg for proc, name in entries for arg in (proc, "vive_" + name)]
            subprocess.run([BIN / "nativeC", "export-many", source, out, *pairs], check=True)
            for proc, name in entries:
                bindings.extend([source, proc, out / f"{name}.rs"])
                obj = out / f"vive_{name}.o"
                subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-I", CORE / "runtime",
                                "-c", obj.with_suffix(".c"), "-o", obj], check=True)
                objects.extend(["-C", f"link-arg={obj}"])
        subprocess.run([rust, "export-many", "--lib-dir", out, *bindings], check=True)
        guard_test = out / "order_bounds"
        arch = ["-mcpu=native"] if platform.machine() in ("arm64", "aarch64") else []
        subprocess.run([os.environ.get("CC", "cc"), "-O3", *arch, "-I", CORE / "runtime",
                        out / "vive_order.c", Path(__file__).with_name("order_bounds.c"), "-o", guard_test],
                       check=True)
        subprocess.run([guard_test], check=True)
        driver = out / "driver.rs"
        driver.write_text(DRIVER)
        subprocess.run([rust, "rustc", "-L", out, "--edition=2021", "-Awarnings", "-O", driver,
                        *objects, "-o", out / "driver"], check=True)
        subprocess.run([out / "driver"], check=True)


if __name__ == "__main__":
    main()
