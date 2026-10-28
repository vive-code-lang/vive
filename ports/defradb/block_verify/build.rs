fn main() {
    let root = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rustc-link-search=native={root}/vive-native");
    println!("cargo:rustc-link-lib=static=vive_block_verify");
    println!("cargo:rerun-if-changed={root}/vive-native/libvive_block_verify.a");
}
