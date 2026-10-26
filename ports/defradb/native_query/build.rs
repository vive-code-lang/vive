fn main() {
    let query = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rustc-link-search=native={query}/vive-native");
    println!("cargo:rustc-link-lib=pthread");
    println!("cargo:rerun-if-changed={query}/vive-native/libvive_query.a");
}
