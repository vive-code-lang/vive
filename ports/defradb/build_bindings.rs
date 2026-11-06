// Build the generated Core workers with the same target and optimization profile as the Rust crate.
use std::{env, fs, path::PathBuf, process::Command};

fn setting(name: &str, target: &str) -> Option<String> {
    let underscored = target.replace('-', "_");
    for key in [format!("{name}_{target}"), format!("{name}_{underscored}"), name.to_owned()] {
        println!("cargo:rerun-if-env-changed={key}");
        if let Ok(value) = env::var(key) { return Some(value); }
    }
    None
}

pub fn compile(view_flags: &[String]) {
    let target = env::var("TARGET").unwrap();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let source = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("vive-bindings");
    let mut sources: Vec<_> = fs::read_dir(&source).unwrap().map(|entry| entry.unwrap().path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("c")).collect();
    sources.sort();
    let cc = PathBuf::from(setting("CC", &target).unwrap_or_else(|| "clang".into()));
    let clang = cc.file_name().unwrap().to_string_lossy().contains("clang");
    let flags = setting("CFLAGS", &target).unwrap_or_default();
    let library = format!("vive_host_{}", env::var("CARGO_PKG_NAME").unwrap().replace('-', "_"));
    let archive = out.join(format!("lib{library}.a"));
    let mut ar = Command::new(setting("AR", &target).unwrap_or_else(|| "ar".into()));
    ar.arg("rcs").arg(&archive);
    println!("cargo:rerun-if-changed={}", source.display());
    for file in sources {
        let obj = out.join(file.file_name().unwrap()).with_extension("o");
        let mut compiler = Command::new(&cc);
        if clang { compiler.arg(format!("--target={target}")); }
        let profile = env::var("OPT_LEVEL").unwrap();
        let status = compiler.args(["-std=c11", "-fPIC", "-fexceptions", "-ffunction-sections"])
            .arg(format!("-O{profile}")).args(flags.split_whitespace()).args(view_flags).arg("-I").arg(&source)
            .arg("-c").arg(&file).arg("-o").arg(&obj).status().unwrap();
        assert!(status.success(), "compiling {}", file.display());
        ar.arg(obj);
    }
    if archive.exists() { fs::remove_file(&archive).unwrap(); }
    assert!(ar.status().unwrap().success());
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static={library}");
}
